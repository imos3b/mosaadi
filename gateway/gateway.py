#!/usr/bin/env python3
"""
بوابة مساعدي: توقف قدّام Ollama و Glances و macmon (والـ NAS و Uptime Kuma و SearXNG لو تبي)،
وكل جهاز يتصل يحتاج مفتاح خاص فيه، وكل شخص له صلاحيات.

بدون أي مكتبات خارجية (Python 3.9 أو أحدث، اللي يجي مع الماك).

الأوامر:
  python3 gateway.py serve            يشغّل البوابة (التركيب يسويه تلقائياً)
  python3 gateway.py pair             رمز ربط جديد لجوالك (يصلح 10 دقايق)
  python3 gateway.py users            يعرض المستخدمين
  python3 gateway.py disable <الاسم>   يوقف شخص
  python3 gateway.py enable <الاسم>    يرجّع شخص
  python3 gateway.py review [أيام|off] حساب مؤقت لمراجعة Apple
  python3 gateway.py version          نسخة البوابة
  python3 gateway.py brief [send]     ملخص الصباح الحين (send = يرسله تنبيه)
  python3 gateway.py merge            يجمع أجهزتك (المالك) في حساب واحد: نفس المحادثات والذاكرة
  python3 gateway.py push-setup <ملف.p8> <Key ID> <Team ID>   تنبيهات الآيفون (مرة وحدة)
  python3 gateway.py push-test        يرسل تنبيه تجربة لأجهزتك
  python3 gateway.py wake-setup <عنوان>  تجهيز تصحية الماك من الـ NAS (مثل http://100.71.65.118:9009)
"""

VERSION = "1.49.4"
# التحديث بضغطة من التطبيق: البوابة تنزّل نفسها من هنا (غيّره في config.json: "update_url")
DEFAULT_UPDATE_URL = "https://imos3b.github.io/mosaadi/gateway/gateway.py"

import base64
import datetime
import difflib
import hashlib
import hmac
import html as htmllib
import io
import http.client
import ipaddress
import json
import math
import os
import re
import secrets
import select
import shlex
import shutil
import socket
import tempfile
import contextlib
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

HOME = os.path.expanduser("~/Library/Application Support/PrivateAI-Gateway")
BACKUPS = os.path.join(HOME, "backups")
IMAGES = os.path.join(HOME, "images")
MAX_IMAGE = 20 * 1024 * 1024
MAX_BACKUP = 200 * 1024 * 1024
MAX_MEMORY = 4000
CONFIG = os.path.join(HOME, "config.json")
USERS = os.path.join(HOME, "users.json")
PAIR = os.path.join(HOME, "pair.json")

LOCK = threading.RLock()  # RLock: نفس الخيط يقدر ياخذه مرتين

# الصلاحيات: كل خدمة لها صلاحية، والمالك عنده كل شي
PERMS = ["chat", "images", "search", "servers", "mac", "nas", "choose_model", "claude"]
SERVICE_PERM = {"ollama": "chat", "glances": "mac", "macmon": "mac", "nas": "nas", "kuma": "servers", "searx": "search",
                "claude": "claude"}
CLAUDE_DEFAULT_LIMIT = 10  # رسائل Claude باليوم لكل شخص (لما يستخدم مفتاح المالك)

# أوامر Ollama المسموحة لغير المالك (القراءة والمحادثة بس، ما يقدر يحذف أو ينزّل موديلات)
OLLAMA_MEMBER_PATHS = {"/", "/api/tags", "/api/chat", "/api/generate", "/api/show", "/api/ps", "/api/version"}


# ─────────── الملفات ───────────

def load(path, default):
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except (FileNotFoundError, ValueError):
        return default


def save(path, data):
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, indent=2)
    os.chmod(tmp, 0o600)
    os.replace(tmp, path)


def token_hash(token):
    return hashlib.sha256(token.encode()).hexdigest()


def new_token():
    return "pa_" + secrets.token_urlsafe(24)


def now():
    return int(time.time())


def find_user(token):
    if not token:
        return None
    h = token_hash(token)
    for u in load(USERS, {"users": []})["users"]:
        # extra_tokens: حساب المراجعة يقدر يكون على أكثر من جهاز
        if any(hmac.compare_digest(t, h) for t in [u.get("token_hash", "")] + u.get("extra_tokens", [])):
            return u
    return None


def touch(user_id):
    """يسجّل آخر استخدام (مرة بالدقيقة كحد أقصى عشان ما نكتب الملف مع كل طلب)."""
    with LOCK:
        data = load(USERS, {"users": []})
        for u in data["users"]:
            if u["id"] == user_id and now() - u.get("last_used", 0) > 60:
                u["last_used"] = now()
                save(USERS, data)
                return


def today():
    return time.strftime("%Y-%m-%d")


def claude_used(u):
    usage = u.get("claude_usage") or {}
    return usage.get("count", 0) if usage.get("day") == today() else 0


def public(u):
    """اللي نرجّعه للتطبيق: بدون المفتاح ومفتاح Claude الخاص."""
    out = {k: v for k, v in u.items() if k not in ("token_hash", "claude_key", "claude_usage", "extra_tokens", "device_id", "memory", "backup_at", "learned", "push", "devices",
                                                     "mem", "mem_proposal", "mem_tidy_at", "last_model", "projects", "tasks", "up")}
    out.setdefault("paired", True)
    out["claude_limit"] = u.get("claude_limit", CLAUDE_DEFAULT_LIMIT)
    out["claude_used"] = claude_used(u)
    out["own_claude_key"] = bool(u.get("claude_key"))
    return out


def has(u, perm):
    return u["role"] == "owner" or bool(u.get("perms", {}).get(perm))


def model_allowed(u, model):
    if u["role"] == "owner":
        return True
    models = u.get("models", [])
    return "*" in models or model in models or model.split(":")[0] in models


# ─────────── الربط بالجوال ───────────

def create_pair_code(role="owner", user_id=None, link=False):
    """link=True: جهاز ثاني لنفس الشخص (نفس الحساب: المحادثات والذاكرة والاسم مشتركة)."""
    code = "".join(secrets.choice("0123456789") for _ in range(6))
    with LOCK:
        data = load(PAIR, {"codes": []})
        data["codes"] = [c for c in data["codes"] if c["expires"] > now()]
        data["codes"].append({"code": code, "role": role, "user_id": user_id, "link": link, "expires": now() + 600})
        save(PAIR, data)
        if user_id and not link:
            users = load(USERS, {"users": []})
            for u in users["users"]:
                if u["id"] == user_id:
                    u["invite_expires"] = now() + 600
            save(USERS, users)
    return code


FAILED = {}   # عنوان ← {"count", "until"}: 5 محاولات غلط من نفس العنوان = قفل 10 دقايق
FAILED_ALL = {"times": []}   # حماية إضافية: 30 محاولة غلط من أي مكان خلال 10 دقايق = قفل للكل


def redeem(code, device, ip="", device_id=""):
    """يحوّل رمز الربط لمفتاح دائم."""
    with LOCK:
        f = FAILED.setdefault(ip, {"count": 0, "until": 0})
        FAILED_ALL["times"] = [t for t in FAILED_ALL["times"] if t > now() - 600]
        if f["until"] > now() or len(FAILED_ALL["times"]) >= 30:
            return None, "محاولات كثيرة غلط. انتظر 10 دقايق."
        pairs = load(PAIR, {"codes": []})
        match = next((c for c in pairs["codes"] if c["code"] == code and c["expires"] > now()), None)
        if not match:
            f["count"] += 1
            FAILED_ALL["times"].append(now())
            if f["count"] >= 5:
                f.update(count=0, until=now() + 600)
            return None, "الرمز غلط أو انتهى. سوّ رمز جديد بأمر: python3 gateway.py pair"
        f["count"] = 0
        if not match.get("reusable"):
            pairs["codes"] = [c for c in pairs["codes"] if c is not match]
            save(PAIR, pairs)

        token = new_token()
        data = load(USERS, {"users": []})
        if match.get("user_id") and match.get("link"):
            # جهاز ثاني لك: نفس الحساب بمفتاح جديد
            user = next((u for u in data["users"] if u["id"] == match["user_id"]), None)
            if not user:
                return None, "المستخدم انحذف."
            user["extra_tokens"] = (user.get("extra_tokens", []) + [token_hash(token)])[-10:]
            user["devices"] = (user.get("devices", []) + [{"name": device, "at": now()}])[-10:]
            user["last_used"] = now()
        elif match.get("user_id"):
            user = next((u for u in data["users"] if u["id"] == match["user_id"]), None)
            if not user:
                return None, "المستخدم انحذف."
            if match.get("reusable"):
                user["extra_tokens"] = (user.get("extra_tokens", []) + [token_hash(token)])[-10:]
            else:
                user["token_hash"] = token_hash(token)
            user["device"] = device
            if device_id:
                user["device_id"] = device_id
            user["paired"] = True
            user["invite_expires"] = 0
            user["last_used"] = now()
        elif device_id and any(u.get("device_id") == device_id and u["role"] == "owner" for u in data["users"]):
            user = next(u for u in data["users"] if u.get("device_id") == device_id and u["role"] == "owner")
            user["token_hash"] = token_hash(token)
            user["device"] = device
            user["disabled"] = False
            user["last_used"] = now()
        else:
            user = {
                "id": secrets.token_hex(4), "name": device or "جوالي", "role": "owner", "device_id": device_id,
                "token_hash": token_hash(token), "perms": {p: True for p in PERMS}, "models": ["*"],
                "disabled": False, "created": now(), "last_used": now(), "device": device, "paired": True,
            }
            data["users"].append(user)
        save(USERS, data)
        return {"token": token, "user": public(user)}, None


# ─────────── البوابة ───────────

_HOME_IP = {"at": 0, "ip": ""}


def home_public_ip():
    """عنوان الإنترنت حق البيت (نفس عنوان الماك برا). نحفظه ١٠ دقايق."""
    if time.time() - _HOME_IP["at"] < 600:
        return _HOME_IP["ip"]
    ip = ""
    for url in ("https://api.ipify.org", "https://ifconfig.me/ip"):
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": "curl"}), timeout=5) as r:
                cand = r.read().decode().strip()
            ipaddress.ip_address(cand)
            ip = cand
            break
        except Exception:
            try:
                cand = subprocess.run(["curl", "-fsS", "--max-time", "5", url], capture_output=True, text=True).stdout.strip()
                ipaddress.ip_address(cand)
                ip = cand
                break
            except Exception:
                continue
    _HOME_IP.update(at=time.time(), ip=ip)
    return ip


class BodyTooLarge(Exception):
    pass


BODY_MAX = 40 << 20        # أكبر رفع (ملف 25MB بـ base64 + هامش)
BODY_MAX_PUBLIC = 8 << 10  # الطلبات بدون تسجيل (الربط): صغيرة


class Gateway(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    server_version = "PrivateAI-Gateway/1"
    timeout = 300   # اتصال بطيء ما يحجز خيط للأبد

    def handle(self):
        try:
            super().handle()
        except (ConnectionResetError, BrokenPipeError, TimeoutError, BodyTooLarge):
            pass  # الجوال قفل الاتصال: عادي

    def log_message(self, fmt, *args):  # سجل مختصر بدون المفاتيح ولا نص البحث (?q=...)
        sys.stderr.write("%s %s\n" % (time.strftime("%H:%M:%S"), re.sub(r"\?\S*", "", fmt % args)))

    # ── ردود جاهزة ──
    def reply(self, code, obj):
        body = json.dumps(obj, ensure_ascii=False).encode()
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def error(self, code, message):
        # نفس شكل أخطاء Ollama عشان التطبيق يعرضها مثل ما هي
        self.reply(code, {"error": message})

    def body(self):
        try:
            n = int(self.headers.get("Content-Length") or 0)
        except ValueError:
            n = 0
        public = urllib.parse.urlsplit(self.path).path == "/gateway/pair"
        if n < 0 or n > (BODY_MAX_PUBLIC if public else BODY_MAX):
            # كبير مرة: نرفض بدون ما نقراه، ونقفل الاتصال
            self.close_connection = True
            try:
                self.reply(413, {"error": "الطلب كبير مرة."})
            except Exception:
                pass
            raise BodyTooLarge()
        return self.rfile.read(n) if n else b""

    def user(self):
        auth = self.headers.get("Authorization", "")
        token = auth[7:].strip() if auth.lower().startswith("bearer ") else ""
        u = find_user(token)
        if not u:
            self.error(401, "مفتاح البوابة غير صحيح. اربط التطبيق من جديد من الإعدادات ← البوابة.")
            return None
        if u.get("disabled"):
            self.error(403, "وصولك للمساعد موقوف.")
            return None
        touch(u["id"])
        return u

    # ── من وين جا الطلب؟ (Tailscale Funnel = الإنترنت العام) ──
    def is_public(self):
        """الطلب جا من الرابط العام (Funnel)؟ البيت وTailscale (الشبكة الخاصة) = لا."""
        if self.headers.get("Tailscale-Funnel-Request"):
            return True
        try:
            ip = ipaddress.ip_address(self.client_address[0])
        except ValueError:
            return True
        if ip.is_loopback:
            # Funnel يوصل عن طريق tailscaled على نفس الماك: فيه X-Forwarded-For وبدون هوية Tailscale
            # (Tailscale يضيف هوية المستخدم لطلبات شبكتك الخاصة بس، ويشيلها لو أحد حاول يزوّرها)
            return bool(self.headers.get("X-Forwarded-For")) and not self.headers.get("Tailscale-User-Login")
        tailnet = ipaddress.ip_network("100.64.0.0/10")
        tailnet6 = ipaddress.ip_network("fd7a:115c:a1e0::/48")
        return not (ip.is_private or ip in tailnet or ip in tailnet6)

    def client_ip(self):
        """عنوان الطرف الثاني الحقيقي (للقفل بعد المحاولات الغلط)، حتى لو جا عن طريق Funnel."""
        ip = self.client_address[0]
        fwd = self.headers.get("X-Forwarded-For", "")
        if ip in ("127.0.0.1", "::1") and fwd:
            return fwd.split(",")[0].strip()[:64]
        return ip

    def admin_blocked(self, method, path):
        """عمليات حساسة: من البيت أو Tailscale بس، مو من الرابط العام."""
        if not self.is_public():
            return False
        # جوالك في البيت بس طلب عن طريق رابط Funnel: نفس عنوان الإنترنت حق البيت = من البيت
        if home_public_ip() and self.client_ip() == home_public_ip():
            return False
        write = method not in ("GET", "HEAD")
        if path in ("/gateway/pair-code", "/gateway/ollama-lock") or path.startswith("/gateway/users"):
            return True
        if path in ("/gateway/update", "/gateway/settings", "/gateway/claude", "/gateway/me/claude") and write:
            return True
        # أوامر تغيّر في سيرفراتك، وإضافة سيرفرات: من البيت أو Tailscale بس (القراءة تشتغل من أي مكان)
        if path == "/gateway/servers/confirm" or (path.startswith("/gateway/servers") and write
                                                  and path not in ("/gateway/servers/ask",) and not path.endswith("/test")):
            return True
        if any(path.startswith("/ollama" + p) for p in
               ("/api/pull", "/api/delete", "/api/create", "/api/copy", "/api/push", "/api/blobs")):
            return True
        return False

    # ── التوجيه ──
    def do_GET(self):
        self.route("GET")

    def do_POST(self):
        self.route("POST")

    def do_PATCH(self):
        self.route("PATCH")

    def do_DELETE(self):
        self.route("DELETE")

    def do_HEAD(self):
        self.route("HEAD")

    def do_PUT(self):
        self.route("PUT")

    def route(self, method):
        try:
            path = urllib.parse.urlsplit(self.path).path
            if path == "/gateway/pair" and method == "POST":
                return self.pair()
            if path == "/" and method in ("GET", "HEAD"):
                return self.reply(200, {"gateway": "PrivateAI", "ok": True, "public": self.is_public(), "gid": gateway_id()})

            u = self.user()
            if not u:
                return
            if self.admin_blocked(method, path):
                return self.error(403, "هذي العملية تشتغل من البيت أو من Tailscale بس، مو من الرابط العام.")
            if path == "/gateway/me":
                return self.me(u)
            if path == "/gateway/settings":
                return self.settings(u, method)
            if path == "/gateway/me/memory":
                return self.memory(u, method)
            if path == "/gateway/me/memory/command" and method == "POST":
                return self.memory_command(u)
            if path == "/gateway/me/memory/undo" and method == "POST":
                return self.memory_undo(u)
            if path == "/gateway/me/memory/proposal" and method == "POST":
                return self.memory_proposal(u)
            if path == "/gateway/me/memory/tidy" and method == "POST":
                threading.Thread(target=tidy_now, args=(u["id"],), daemon=True).start()
                return self.reply(200, {"started": True})
            if path == "/gateway/context" and method == "POST":
                req = json.loads(self.body() or b"{}")
                return self.reply(200, build_context(u, str(req.get("q", ""))[:2000], str(req.get("conversation", ""))[:64]))
            if path.startswith("/gateway/projects"):
                return self.projects_api(u, method, path)
            if path.startswith("/gateway/tasks"):
                return self.tasks_api(u, method, path)
            if path.startswith("/gateway/servers"):
                return self.servers_api(u, method, path)
            if path.startswith("/gateway/automations"):
                return self.automations_api(u, method)
            if path == "/gateway/readlater":
                return self.readlater_api(u, method)
            if path == "/gateway/backup/check" and method == "POST":
                return self.backup_check_api(u)
            if path == "/gateway/skills":
                return self.skills_api(u, method)
            if path == "/gateway/spend":
                return self.spend_api(u, method)
            if path == "/gateway/widgets":
                if u["role"] != "owner":
                    return self.error(403, "للمالك بس.")
                if method == "POST":
                    req = json.loads(self.body() or b"{}")
                    act = req.get("action")
                    if act == "suggest":
                        return self.reply(200, widgets_data(u, widget_suggest(str(req.get("text", ""))[:300])))
                    if act == "preview":
                        return self.reply(200, widgets_data(u, {"id": req.get("id"), "name": str(req.get("name", "")),
                                                                "keys": [str(k) for k in req.get("keys", [])][:4]}))
                    with _INGEST:
                        ws = load(widgets_file(u["id"]), [])
                        if act == "save":
                            keys = [k for k in req.get("keys", []) if k in WIDGET_BLOCKS][:4]
                            name = re.sub(r"[\x00-\x1f]", "", str(req.get("name", "")).strip())[:20] or "ودجت"
                            if not keys:
                                return self.error(400, "اختر شي يعرضه.")
                            wid = str(req.get("id") or "")
                            w = next((x for x in ws if x["id"] == wid), None)
                            if w:
                                w.update(name=name, keys=keys)
                            else:
                                ws.append({"id": secrets.token_hex(4), "name": name, "keys": keys, "at": int(time.time())})
                                ws = ws[-12:]
                        elif act == "delete":
                            ws = [x for x in ws if x["id"] != str(req.get("id", ""))]
                        else:
                            return self.error(400, "طلب غلط.")
                        save(widgets_file(u["id"]), ws)
                return self.reply(200, widgets_data(u))
            if path == "/gateway/logo" and method == "GET":
                if u["role"] != "owner":
                    return self.error(403, "للمالك بس.")
                dom = urllib.parse.parse_qs(urllib.parse.urlsplit(self.path).query).get("d", [""])[0].lower()
                if not logo_allowed(dom, u["id"]):
                    return self.error(400, "موقع غلط.")
                data = logo_fetch(dom)
                if not data:
                    return self.error(404, "ما فيه شعار.")
                ctype = "image/png" if data[:4] == b"\x89PNG" else "image/jpeg" if data[:3] == b"\xff\xd8\xff" else "image/x-icon" if data[:4] == b"\x00\x00\x01\x00" else "application/octet-stream"
                self.send_response(200)
                self.send_header("Content-Type", ctype)
                self.send_header("Content-Length", str(len(data)))
                self.send_header("Cache-Control", "private, max-age=604800")
                self.end_headers()
                self.wfile.write(data)
                return
            if path == "/gateway/image/settings":
                return self.image_settings_api(u, method)
            if path == "/gateway/image" and method == "POST" or path.startswith("/gateway/image/job/"):
                return self.image_api(u, method, path)
            if path == "/gateway/export" and method == "POST":
                return self.export_api(u)
            if path.startswith("/gateway/calendar"):
                return self.calendar_api(u, method, path)
            if path == "/gateway/travel":
                return self.travel_api(u, method)
            if path == "/gateway/dine":
                return self.dine_api(u, method)
            if path.startswith("/gateway/checkin"):
                return self.checkin_api(u, method, path)
            if path == "/gateway/eta" and method == "POST":
                return self.eta_api(u)
            if path.startswith("/gateway/assist/"):
                return self.assist_api(u, method, path)
            if path == "/gateway/learn":
                try:
                    if method == "POST":
                        return self.reply(200, learn_api_action(u["id"], u["role"] == "owner", json.loads(self.body() or b"{}")))
                    return self.reply(200, learn_public(u["id"], u["role"] == "owner"))
                except Exception as e:
                    sys.stderr.write("learn: %s\n" % e)
                    return self.error(400, str(e)[:200])
            if path == "/gateway/me/home" and method == "POST":
                req = json.loads(self.body() or b"{}")
                try:
                    home = None if req.get("clear") else {"lat": round(float(req["lat"]), 5), "lng": round(float(req["lng"]), 5)}
                except (KeyError, TypeError, ValueError):
                    return self.error(400, "الموقع غلط.")
                update_user(u["id"], lambda x: x.update(home=home) if home else x.pop("home", None))
                return self.reply(200, {"home": bool(home)})
            if path == "/gateway/calendar/parse" and method == "POST":
                return self.calendar_parse(u)
            if path == "/gateway/me/archive" and method == "DELETE":
                conv = urllib.parse.parse_qs(urllib.parse.urlsplit(self.path).query).get("conversation", [""])[0]
                if conv:
                    archive_forget(u["id"], conv[:64])
                else:
                    with ARCHIVE_LOCK:
                        save(_mem_file(u["id"], "archive"), [])
                return self.reply(200, {"ok": True})
            if path == "/gateway/me/learn" and method == "POST":
                return self.learn(u)
            if path == "/gateway/me/backup":
                return self.backup(u, method)
            if path.startswith("/gateway/me/images/"):
                return self.image(u, method, path.rsplit("/", 1)[-1])
            if path == "/gateway/me/name" and method == "POST":
                return self.set_name(u)
            if path == "/gateway/me/push" and method == "POST":
                return self.register_push(u)
            if path == "/gateway/me/push/test" and method == "POST":
                return self.reply(200, {"sent": send_push(u["id"], "مساعدي", "تجربة ✓ الإشعارات شغالة")})
            if path == "/gateway/brief":
                return self.brief_api(u, method)
            if path == "/gateway/studies" and method == "GET":
                return self.studies_api(u)
            if path == "/gateway/extract" and method == "POST":
                return self.extract_api(u)
            if path == "/gateway/tts":
                return self.tts_api(u, method)
            if path == "/gateway/video" or path.startswith("/gateway/video/"):
                return self.video_api(u, method, path)
            if path == "/gateway/audio" and method == "POST":
                return self.audio_upload(u)
            if path.startswith("/gateway/jobs/"):
                return self.job_api(u, method, path)
            if path == "/gateway/jobs" and method == "GET":
                return self.job_find(u)
            if path == "/gateway/pair-code" and method == "POST":
                if u["role"] != "owner":
                    return self.error(403, "للمالك بس.")
                # جهاز ثاني لك: ينربط بنفس حسابك (نفس المحادثات والذاكرة)
                return self.reply(200, {"code": create_pair_code("owner", u["id"], link=True), "expires_in": 600})
            if path == "/gateway/ollama-lock":
                if u["role"] != "owner":
                    return self.error(403, "للمالك بس.")
                if method == "POST":
                    req = json.loads(self.body() or b"{}")
                    err = set_ollama_lock(bool(req.get("locked")))
                    if err:
                        return self.error(500, err)
                return self.reply(200, {"locked": ollama_locked()})
            if path.startswith("/gateway/users"):
                return self.users(u, method, path)
            if path == "/gateway/version":
                return self.reply(200, {"version": VERSION})
            if path == "/gateway/update":
                return self.update(u, method)
            if path == "/gateway/disk":
                if u["role"] != "owner":
                    return self.error(403, "للمالك بس.")
                du = shutil.disk_usage(os.path.expanduser("~"))
                return self.reply(200, {"total": du.total, "free": du.free})
            if path == "/gateway/claude":
                return self.claude_shared(u, method)
            if path == "/gateway/me/claude":
                return self.claude_own(u, method)
            if path.startswith("/claude/"):
                return self.claude(u, method, path[len("/claude"):])

            parts = path.split("/", 2)  # ['', 'ollama', 'api/chat']
            service = parts[1] if len(parts) > 1 else ""
            rest = "/" + (parts[2] if len(parts) > 2 else "")
            upstream = load(CONFIG, {}).get("upstreams", {}).get(service)
            if service not in SERVICE_PERM or not upstream:
                return self.error(404, "الخدمة هذي مو مضافة في البوابة.")
            if not has(u, SERVICE_PERM[service]):
                return self.error(403, "ما عندك صلاحية لهذي الخدمة.")
            if service == "ollama":
                return self.ollama(u, method, rest)
            return self.proxy(method, upstream, rest, self.body() if method in ("POST", "PATCH") else None)
        except (BrokenPipeError, ConnectionResetError, BodyTooLarge):
            pass  # الجوال قفل الاتصال (مثل زر الإيقاف)، أو الطلب كبير ورفضناه
        except Exception as e:  # نرجّع خطأ واضح بدل ما ينقطع الاتصال
            try:
                self.error(500, "خطأ في البوابة: %s" % e)
            except Exception:
                pass

    # ── Ollama مع التحقق من الصلاحيات ──
    def ollama(self, u, method, rest):
        self.skill_used = None
        upstream = load(CONFIG, {})["upstreams"]["ollama"]
        owner = u["role"] == "owner"
        if not owner and rest not in OLLAMA_MEMBER_PATHS:
            return self.error(403, "هذي العملية للمالك بس.")

        data = self.body() if method in ("POST", "DELETE") else None
        if rest in ("/api/chat", "/api/generate") and data:
            req = json.loads(data or b"{}")
            model = req.get("model", "")
            if not model_allowed(u, model):
                return self.error(403, "الموديل %s مو مسموح لك." % model)
            msgs = req.get("messages", [])
            with_images = bool(req.get("images")) or any(m.get("images") for m in msgs)
            if with_images and not has(u, "images"):
                return self.error(403, "إرسال الصور مو مسموح لك.")
            # المهارات: لو رسالتك تطابق مهارة، نضيف تعليماتها
            if rest == "/api/chat" and self.headers.get("X-Skills") != "off":
                try:
                    sk = skill_apply(u, req)
                    if sk:
                        self.skill_used = sk["name"]
                        data = json.dumps(req).encode()
                except Exception as e:
                    sys.stderr.write("skills: %s\n" % e)

        if rest == "/api/tags" and method == "GET" and not owner:
            # نعرض له الموديلات المسموحة بس
            status, body = self.fetch(upstream, rest)
            if status == 200:
                tags = json.loads(body)
                tags["models"] = [m for m in tags.get("models", []) if model_allowed(u, m.get("name", ""))]
                return self.reply(200, tags)
            return self.error(status, "Ollama رد بخطأ.")

        if rest == "/api/pull" and method == "POST" and data:
            return self.pull_stream(upstream, data)
        if rest == "/api/chat" and method == "POST" and data:
            # موديل embeddings (مثل embeddinggemma) ما يسولف: نحوّل لموديل محادثة بدل الخطأ
            try:
                req = json.loads(data)
                if is_embed_model(req.get("model", "")):
                    req["model"] = pick_local_model()
                    data = json.dumps(req).encode()
            except (ValueError, AttributeError):
                pass
        if rest == "/api/chat" and method == "POST" and data and json.loads(data).get("stream", True) is not False:
            return self.chat_job(u, upstream, data)
        if rest in ("/api/chat", "/api/generate"):
            # نعدّ المحادثات الشغالة: التعلّم ينتظر لين Ollama يفضى
            with BUSY_LOCK:
                BUSY["active"] += 1
            try:
                return self.proxy(method, upstream, rest, data)
            finally:
                with BUSY_LOCK:
                    BUSY["active"] -= 1
                    BUSY["last"] = time.time()
        return self.proxy(method, upstream, rest, data)

    # ── وضع «دراسات»: أبحاث حقيقية من OpenAlex و PubMed ──
    def studies_api(self, u):
        if not has(u, "chat"):
            return self.error(403, "ما عندك صلاحية.")
        q = (urllib.parse.parse_qs(urllib.parse.urlparse(self.path).query).get("q") or [""])[0].strip()[:300]
        if not q:
            return self.error(400, "السؤال فاضي.")
        try:
            n = max(3, min(int((urllib.parse.parse_qs(urllib.parse.urlparse(self.path).query).get("n") or ["8"])[0]), 15))
        except ValueError:
            n = 8
        return self.reply(200, {"query": q, "studies": find_studies(q, n)})

    # ── نص أي ملف (Word / Excel / PowerPoint / EPUB / HTML …) للتطبيق ──
    def extract_api(self, u):
        if not has(u, "chat"):
            return self.error(403, "ما عندك صلاحية.")
        n = int(self.headers.get("Content-Length") or 0)
        if n > 25_000_000:
            return self.error(413, "الملف كبير (أكثر من 25MB).")
        name = urllib.parse.unquote(self.headers.get("X-Filename", "file"))[:200]
        try:
            text, pages = extract_text(name, self.body())
        except Exception as e:
            return self.error(422, "ما قدرت أقرأ الملف: %s" % e)
        if not text.strip():
            return self.error(422, "الملف ما فيه نص أقدر أقراه.")
        return self.reply(200, {"name": name, "text": text[:300_000], "pages": pages})

    # ── المشاريع ──
    def projects_api(self, u, method, path):
        if not has(u, "chat"):
            return self.error(403, "ما عندك صلاحية.")
        parts = [p for p in path.split("/")[3:] if p]      # [id, files, fid] …
        pid = re.sub(r"[^0-9a-f]", "", parts[0]) if parts else ""

        def listing(x):
            return [{k: p.get(k) for k in ("id", "name", "instructions", "convs", "files", "created")}
                    for p in x.get("projects", [])]
        if not parts:
            if method == "GET":
                return self.reply(200, {"projects": listing(u)})
            if method == "POST":
                req = json.loads(self.body() or b"{}")
                res = {}

                def put(x):
                    ps = x.setdefault("projects", [])
                    p = next((p for p in ps if p["id"] == req.get("id")), None)
                    if p is None:
                        if len(ps) >= 50:
                            return
                        p = {"id": secrets.token_hex(4), "convs": [], "files": [], "created": int(time.time())}
                        ps.insert(0, p)
                    p["name"] = _norm(req.get("name", p.get("name", "مشروع"))) [:60] or "مشروع"
                    p["instructions"] = str(req.get("instructions", p.get("instructions", "")))[:4000]
                    res["p"] = p
                    res["all"] = listing(x)
                update_user(u["id"], put)
                return self.reply(200, {"project": res.get("p"), "projects": res.get("all", [])})
        if len(parts) == 1 and method == "DELETE":
            update_user(u["id"], lambda x: x.update(projects=[p for p in x.get("projects", []) if p["id"] != pid]))
            try:
                os.remove(_proj_file(u["id"], pid))
            except OSError:
                pass
            return self.reply(200, {"projects": listing(find_user_by_id(u["id"]))})
        if len(parts) == 2 and parts[1] == "conversations" and method == "POST":
            req = json.loads(self.body() or b"{}")
            conv = str(req.get("conversation", ""))[:64]

            def link(x):
                for p in x.get("projects", []):
                    p["convs"] = [c for c in p.get("convs", []) if c != conv]   # محادثة وحدة = مشروع واحد
                    if p["id"] == pid and req.get("add", True) and conv:
                        p["convs"].insert(0, conv)
                        p["convs"] = p["convs"][:500]
            update_user(u["id"], link)
            return self.reply(200, {"projects": listing(find_user_by_id(u["id"]))})
        if len(parts) >= 2 and parts[1] == "files":
            proj = next((p for p in u.get("projects", []) if p["id"] == pid), None)
            if not proj:
                return self.error(404, "المشروع مو موجود.")
            path_store = _proj_file(u["id"], pid)
            if method == "POST" and len(parts) == 2:
                if len(proj.get("files", [])) >= PROJECT_MAX_FILES:
                    return self.error(400, "وصلت الحد (%d ملف)." % PROJECT_MAX_FILES)
                n = int(self.headers.get("Content-Length") or 0)
                if n > 25_000_000:
                    return self.error(413, "الملف كبير (أكثر من 25MB).")
                name = urllib.parse.unquote(self.headers.get("X-Filename", "file"))[:200]
                data = self.body()
                try:
                    if self.headers.get("X-Plain-Text") == "1":
                        text = data.decode("utf-8", "ignore")
                    else:
                        text, _ = extract_text(name, data)
                except Exception as e:
                    return self.error(422, "ما قدرت أقرأ الملف: %s" % e)
                text = text[:PROJECT_FILE_CHARS]
                if not text.strip():
                    return self.error(422, "الملف ما فيه نص أقدر أقراه.")
                fid = secrets.token_hex(4)
                with ARCHIVE_LOCK:
                    store = load(path_store, {"chunks": []})
                    store["chunks"] += [{"file": name, "fid": fid, "text": c, "emb": None} for c in _chunks(text)]
                    save(path_store, store)
                meta = {"id": fid, "name": name, "chars": len(text), "at": int(time.time())}

                def add(x):
                    for p in x.get("projects", []):
                        if p["id"] == pid:
                            p.setdefault("files", []).append(meta)
                update_user(u["id"], add)
                EMBED_EVENT.set()
                return self.reply(200, {"file": meta, "projects": listing(find_user_by_id(u["id"]))})
            if method == "DELETE" and len(parts) == 3:
                fid = re.sub(r"[^0-9a-f]", "", parts[2])
                with ARCHIVE_LOCK:
                    store = load(path_store, {"chunks": []})
                    store["chunks"] = [c for c in store["chunks"] if c.get("fid") != fid]
                    save(path_store, store)

                def rm(x):
                    for p in x.get("projects", []):
                        if p["id"] == pid:
                            p["files"] = [f for f in p.get("files", []) if f["id"] != fid]
                update_user(u["id"], rm)
                return self.reply(200, {"projects": listing(find_user_by_id(u["id"]))})
        return self.error(404, "مو موجود.")

    # ── المهام المجدولة ──
    def tasks_api(self, u, method, path):
        if not has(u, "chat"):
            return self.error(403, "ما عندك صلاحية.")
        parts = [p for p in path.split("/")[3:] if p]

        def listing(x):
            return [{k: v for k, v in t.items() if k != "running_since"} for t in x.get("tasks", [])]
        if not parts:
            if method == "GET":
                return self.reply(200, {"tasks": listing(u)})
            if method == "POST":
                req = json.loads(self.body() or b"{}")
                res = {}
                # ملخص الإيميل يقرأ Mail اللي في الماك (حسابات المالك)، ومهام السيرفرات للمالك بس
                if u.get("role") != "owner" and (req.get("kind") in ("email", "watch", "updates", "reboot", "disk", "backup") or
                                                 next((t.get("kind") for t in u.get("tasks", []) if t["id"] == req.get("id")), "")
                                                 in ("email", "watch", "updates", "reboot", "disk", "backup")):
                    return self.error(403, "هذي المهمة للمالك بس، لأنها تقرأ إيميل الماك أو السيرفرات.")

                def put(x):
                    ts = x.setdefault("tasks", [])
                    old = next((t for t in ts if t["id"] == req.get("id")), None)
                    if old is None and len(ts) >= TASKS_MAX:
                        return
                    t = clean_task(req, old)
                    if old is None:
                        ts.insert(0, t)
                    else:
                        ts[ts.index(old)] = t
                    res["t"] = t
                update_user(u["id"], put)
                if not res.get("t"):
                    return self.error(400, "وصلت الحد (%d مهمة)." % TASKS_MAX)
                return self.reply(200, {"task": res["t"], "tasks": listing(find_user_by_id(u["id"]))})
        if parts == ["parse"] and method == "POST":
            req = json.loads(self.body() or b"{}")
            text = str(req.get("text", "")).strip()[:1000]
            model = pick_local_model(str(req.get("model") or ""))
            if not text or not model:
                return self.error(400, "يحتاج موديل محلي.")
            now_dt = datetime.datetime.now()
            prompt = (TASK_PARSE_PROMPT.replace("{today}", now_dt.date().isoformat())
                      .replace("{weekday}", DAYS_AR[(now_dt.weekday() + 1) % 7])
                      .replace("{now}", now_dt.strftime("%H:%M")).replace("{text}", text))
            try:
                out = ask_json(model, prompt, timeout=180)
            except Exception as e:
                return self.error(502, "ما قدرت أفهم المهمة: %s" % e)
            if not out.get("title") and not out.get("prompt"):
                return self.error(422, "ما فهمت وش تبي أجدول.")
            res = {}

            def put(x):
                ts = x.setdefault("tasks", [])
                if len(ts) >= TASKS_MAX:
                    return
                t = clean_task(dict(out, model=str(req.get("model") or "")))
                ts.insert(0, t)
                res["t"] = t
            update_user(u["id"], put)
            if not res.get("t"):
                return self.error(400, "وصلت الحد (%d مهمة)." % TASKS_MAX)
            return self.reply(200, {"task": res["t"], "reply": _norm(out.get("reply", ""))[:200]})
        tid = re.sub(r"[^0-9a-f]", "", parts[0])
        task = next((t for t in u.get("tasks", []) if t["id"] == tid), None)
        if not task:
            return self.error(404, "المهمة مو موجودة.")
        if len(parts) == 1 and method == "DELETE":
            update_user(u["id"], lambda x: x.update(tasks=[t for t in x.get("tasks", []) if t["id"] != tid]))
            try:
                os.remove(_mem_file(u["id"], "task-" + tid))
            except OSError:
                pass
            return self.reply(200, {"tasks": listing(find_user_by_id(u["id"]))})
        if parts[1:] == ["runs"]:
            return self.reply(200, {"runs": load(_mem_file(u["id"], "task-" + tid), [])})
        if parts[1:] == ["run"] and method == "POST":
            threading.Thread(target=_run_task_safe, args=(u["id"], dict(task)), daemon=True).start()
            return self.reply(200, {"started": True})
        return self.error(404, "مو موجود.")

    # ── الأتمتة ──
    def automations_api(self, u, method):
        if not has(u, "chat"):
            return self.error(403, "ما عندك صلاحية.")
        if method == "POST":
            req = json.loads(self.body() or b"{}")
            key = str(req.get("key", ""))
            if "live" in req:
                update_user(u["id"], lambda x: x.update(live_off=not bool(req["live"])))
                if not req["live"]:
                    for k in [k for k in LIVE_SENT if k[0] == u["id"]]:
                        LIVE_SENT.pop(k, None)
                return self.reply(200, auto_listing(find_user_by_id(u["id"])))
            if req.get("ship") and req.get("op") in ("done", "hide"):
                # من التطبيق: «وصلت» أو «شيلها» لشحنة
                path = _mem_file(u["id"], "shipments")
                with _INGEST:
                    ships = load(path, [])
                    for x in ships:
                        if x.get("key") == str(req["ship"]):
                            if req["op"] == "done":
                                x.update(status="وصلت", delivered=int(time.time()))
                            else:
                                x["hidden"] = int(time.time())
                    save(path, ships)
                return self.reply(200, auto_listing(find_user_by_id(u["id"])))
            txt = str(req.get("text") or "").strip()
            num, link = tracking_from_links(re.findall(r"https?://\S+", txt))
            if not num and re.fullmatch(r"[A-Za-z0-9\-]{8,40}", txt) and re.search(r"\d{5}", txt):
                num = txt.upper()
            if num:
                # رقم تتبع ملصوق (أو رابط تتبع): نضيفه للشحنات مباشرة
                path = _mem_file(u["id"], "shipments")
                ships = load(path, [])
                if not any(x.get("tracking") == num for x in ships):
                    rec = {"key": _key("ship", num), "vendor": "", "carrier": "", "tracking": num, "status": "",
                           "created": int(time.time()), "updated": int(time.time()), "manual": True}
                    if link and num in link:
                        rec["link"] = link[:400]
                    ships.append(rec)
                    save(path, ships[-40:])
                    has_key = bool(load(CONFIG, {}).get("track17_key"))
                    added = ["📦 أضفت رقم التتبع %s%s" % (num, "" if has_key else " (حط مفتاح 17TRACK عشان أتابعه)")]
                    if has_key:
                        threading.Thread(target=t17_tick, args=(u["id"],), daemon=True).start()
                else:
                    added = ["📦 رقم التتبع %s موجود من قبل" % num]
                out = auto_listing(find_user_by_id(u["id"]))
                out["added"] = added
                return self.reply(200, out)
            if req.get("text"):
                # تأكيد حجز (أو شحنة) ملصوق من التطبيق: نطلّع الحجز ونضيفه
                model = pick_local_model(u.get("last_model", ""))
                if not model:
                    return self.error(503, "ما فيه موديل محلي شغّال.")
                _, _, news = email_extras(u["id"], {"bookings": True, "shipments": True, "bills": True},
                                          [{"from": "", "subject": "", "body": str(req["text"])[:6000]}], model, force=True)
                out = auto_listing(find_user_by_id(u["id"]))
                out["added"] = news
                return self.reply(200, out)
            d = next((x for x in AUTO_DEFS if x[0] == key), None)
            if not d:
                return self.error(400, "مو موجودة.")
            if d[2] and u["role"] != "owner":
                return self.error(403, "للمالك بس.")
            auto_set(u["id"], key, bool(req.get("enabled")), req)
        if method == "DELETE":
            req = json.loads(self.body() or b"{}")
            bid = str(req.get("booking", ""))
            path = _mem_file(u["id"], "bookings")
            save(path, [b for b in load(path, []) if b["id"] != bid])
        return self.reply(200, auto_listing(find_user_by_id(u["id"])))

    def backup_check_api(self, u):
        """وأنت تعدّل مسار النسخ: موجود؟ وإذا لا، وش أقرب مسار في السيرفر."""
        if u["role"] != "owner":
            return self.error(403, "للمالك بس.")
        req = json.loads(self.body() or b"{}")
        servers = {x["id"]: x for x in load(CONFIG, {}).get("servers", [])}
        sv = servers.get(str(req.get("server", "")))
        path = str(req.get("path", "")).strip()
        if not sv or not path.startswith("/"):
            return self.reply(200, {"exists": None})
        r = ssh_run(sv, "test -d %s && echo YES || echo NO" % shlex.quote(path.rstrip("/") or "/"), timeout=20)
        out = r.get("output", "")
        if "YES" in out:
            return self.reply(200, {"exists": True})
        if "NO" not in out:
            return self.reply(200, {"exists": None, "error": "ما قدرت أوصل للسيرفر."})
        return self.reply(200, {"exists": False, "suggest": backup_path_suggest(sv, path)})

    def export_api(self, u):
        req = json.loads(self.body() or b"{}")
        fmt = str(req.get("format", "")).lower()
        if fmt not in EXPORT_FMT:
            return self.error(400, "الصيغة لازم تكون docx أو xlsx أو pptx.")
        md = str(req.get("markdown") or "")[:400000]
        title = str(req.get("title") or "").strip()[:120] or "مساعدي"
        if not md.strip() and not req.get("images"):
            return self.error(400, "ما فيه محتوى أصدّره.")
        make, mime, label = EXPORT_FMT[fmt]
        try:
            data, meta = make(title, md, _images(req.get("images")))
        except Exception as e:
            sys.stderr.write("export %s: %s\n" % (fmt, e))
            return self.error(500, "ما قدرت أسوي الملف: %s" % e)
        return self.reply(200, {"name": export_name(title, fmt), "mime": mime, "size": len(data),
                                "meta": " · ".join(x for x in (label, meta) if x),
                                "data": base64.b64encode(data).decode()})

    def calendar_api(self, u, method, path):
        if u["role"] != "owner":
            return self.error(403, "تقويم iCloud للمالك بس.")
        cfg = ical_load()
        if path == "/gateway/calendar":
            if method == "POST":
                req = json.loads(self.body() or b"{}")
                if req.get("action") == "unlink":
                    ical_save({})
                    return self.reply(200, ical_public({}))
                if req.get("action") == "refresh" and cfg.get("home"):
                    try:
                        cfg["cals"] = ical_list(cfg["home"], (cfg["user"], cfg["pass"]))
                    except Exception as e:
                        return self.error(502, str(e))
                ids = {c["id"] for c in cfg.get("cals", [])}
                if isinstance(req.get("on"), list):
                    cfg["on"] = [x for x in req["on"] if x in ids]
                if req.get("add_to") in ids:
                    cfg["add_to"] = req["add_to"]
                if "remind" in req:
                    cfg["remind"] = max(0, min(int(_num(req["remind"]) or 0), 24 * 60))
                if cfg.get("user"):
                    ical_save(cfg)
            return self.reply(200, ical_public(cfg))
        if path == "/gateway/calendar/events" and method == "GET":
            q = urllib.parse.parse_qs(urllib.parse.urlsplit(self.path).query)
            try:
                a = datetime.datetime.strptime(q["from"][0], "%Y-%m-%d")
                b = datetime.datetime.strptime(q["to"][0], "%Y-%m-%d")
            except (KeyError, ValueError):
                return self.error(400, "التاريخ غلط.")
            if not cfg.get("user"):
                return self.error(409, "iCloud مو مربوط. اربطه من الماك: python3 gateway.py icloud-link")
            if (b - a).days > 62:
                b = a + datetime.timedelta(days=62)
            try:
                return self.reply(200, {"events": ical_events(a, b, cfg)})
            except Exception as e:
                return self.error(502, str(e))
        if path == "/gateway/calendar/event" and method == "POST":
            req = json.loads(self.body() or b"{}")
            try:
                name = ical_add(req, cfg)
            except ValueError:
                return self.error(400, "وقت الموعد غلط.")
            except Exception as e:
                return self.error(502, str(e))
            return self.reply(200, {"ok": True, "calendar": name})
        return self.error(404, "مو موجود")

    def spend_api(self, u, method):
        if u["role"] != "owner":
            return self.error(403, "للمالك بس.")
        uid = u["id"]
        if method == "POST":
            req = json.loads(self.body() or b"{}")
            act = req.get("action")
            with _SPEND_EDIT:
                d = spend_load(uid)
                st = d["settings"]
                if act == "settings":
                    for k in ("enabled", "sms", "mail", "subs", "weekly", "each", "renew", "alert_dupe", "alert_fx"):
                        if k in req:
                            st[k] = bool(req[k])
                    for k in ("budget", "big"):
                        if k in req:
                            st[k] = max(0, min(int(_num(req[k])), 10_000_000))
                    if isinstance(req.get("limits"), dict):
                        # حد لكل فئة (0 = بدون حد)
                        lim = {}
                        for c, v in req["limits"].items():
                            n = max(0, min(int(_num(v) or 0), 10_000_000))
                            if c in SPEND_CATS and n:
                                lim[c] = n
                        st["limits"] = lim
                    if isinstance(req.get("extra_senders"), list):
                        new = [re.sub(r"[^\w .@-]", "", str(x))[:40] for x in req["extra_senders"] if str(x).strip()][:20]
                        if set(new) - set(st["extra_senders"]):
                            d["mail_at"] = min(d.get("mail_at") or 0, time.time() - 40 * 86400) or time.time() - 40 * 86400   # مرسل جديد: نقرأ إيميلاته لآخر 40 يوم
                        st["extra_senders"] = new
                elif act == "card":
                    c = d["cards"].get(str(req.get("key", "")))
                    if not c:
                        return self.error(404, "ما لقيت البطاقة.")
                    if "include" in req:
                        c["include"] = bool(req["include"])
                    if "label" in req:
                        c["label"] = _norm(str(req["label"]))[:30]
                elif act == "tx":
                    t = d["tx"].get(str(req.get("id", "")))
                    if not t:
                        return self.error(404, "ما لقيت العملية.")
                    if req.get("category") in SPEND_CATS:
                        t["category"] = req["category"]
                        t["cat_user"] = True
                        mk = spend_merchant_key(t.get("merchant", ""))
                        if req.get("only_this"):
                            t["cat_one"] = True   # هذي العملية بس
                        elif len(mk) >= 3:
                            # نفس المحل: القديمة والجاية تاخذ نفس التصنيف
                            d.setdefault("cat_rules", {})[mk] = req["category"]
                            for o in d["tx"].values():
                                if spend_same_merchant(spend_merchant_key(o.get("merchant", "")), mk) and not o.get("cat_one"):
                                    o["category"] = req["category"]
                    if "excluded" in req:
                        t["excluded"] = bool(req["excluded"])
                elif act == "sub":
                    # الاشتراكات: «مو اشتراك»، «لغيته»، والتذكير لكل اشتراك
                    k = _sub_key(str(req.get("key", "")))
                    op = req.get("op")
                    if len(k) < 3 or op not in ("ignore", "unignore", "cancel", "mute", "unmute", "domain"):
                        return self.error(400, "طلب غلط.")
                    if op == "domain":
                        dom = re.sub(r"^https?://|/.*$|^www\.", "", str(req.get("text", "")).strip().lower())
                        doms = d.setdefault("sub_domain", {})
                        if not dom:
                            doms.pop(k, None)
                        elif not _DOMAIN_RE.match(dom):
                            return self.error(400, "اكتب موقع مثل netflix.com")
                        else:
                            doms[k] = dom
                            if len(doms) > 200:
                                doms.pop(next(iter(doms)))
                    ign, mute, canc = set(d.get("sub_ignore", [])), set(d.get("sub_mute", [])), d.setdefault("sub_cancel", {})
                    if op == "ignore": ign.add(k)
                    elif op == "unignore": ign.discard(k)
                    elif op == "mute": mute.add(k)
                    elif op == "unmute": mute.discard(k)
                    elif op == "cancel": canc[k] = int(time.time())
                    d["sub_ignore"], d["sub_mute"] = sorted(ign)[:200], sorted(mute)[:200]
                elif act in ("ingest", "paste", "applepay"):
                    pass
                elif act != "scan":
                    return self.error(400, "طلب غلط.")
                if act not in ("ingest", "paste", "applepay"):
                    save(spend_file(uid), d)
            if act == "applepay":
                # أتمتة «المعاملة» في الآيفون: المبلغ والمحل واسم البطاقة (بطاقات برا اللي تنبيهاتها من تطبيقها بس)
                if req.get("test"):
                    send_push(uid, "وصلت ✓", "مساعدي يستقبل عمليات Apple Pay.", {"open": "spend"})
                    return self.reply(200, {"ok": True, "queued": 0})
                tx = spend_applepay_tx(req)
                if not tx:
                    return self.error(400, "ما فهمت المبلغ.")
                threading.Thread(target=spend_ingest, args=(uid, [{"id": tx["id"], "src": "applepay", "text": tx["text"],
                                 "bank": tx["bank"], "bank_name": tx["bank_name"], "at": tx["at"]}], "applepay"),
                                 kwargs={"parsed": {tx["id"]: tx}}, daemon=True).start()
                return self.reply(200, {"ok": True, "queued": 1})
            if act == "ingest" and req.get("test"):
                send_push(uid, "وصلت ✓", "مساعدي يستقبل رسايل البنك من جوالك.", {"open": "spend"})
                return self.reply(200, {"ok": True, "queued": 0})
            if act == "ingest":
                # رسايل البنوك من الجوال (اختصار الآيفون أو الأندرويد): نرد على طول، والقراءة بالخلفية
                src = "android" if req.get("src") == "android" else "iphone"
                raw = req.get("msgs") if isinstance(req.get("msgs"), list) else [req]
                # رسايل شركات الشحن: للشحنات بس (ما تنحسب مصروف)
                ships_in = [x for x in raw[:2000] if isinstance(x, dict) and ship_like(str(x.get("text") or ""), str(x.get("sender") or ""))]
                if ships_in:
                    threading.Thread(target=ship_sms, args=(uid, ships_in), daemon=True).start()
                msgs = spend_phone_msgs(raw[:2000], src, d["settings"].get("extra_senders") or [])
                msgs = [m for m in msgs if not (m["bank"] == "other" and ship_like(m["text"], m["sender"]))]
                threading.Thread(target=spend_ingest, args=(uid, msgs, src), daemon=True).start()
                return self.reply(200, {"ok": True, "queued": len(msgs) + len(ships_in)})
            if act == "paste":
                msgs = spend_phone_msgs([{"text": req.get("text", "")}], "paste", [], keep_all=True)
                if not msgs:
                    return self.error(400, "الصق نص الرسالة.")
                got = spend_parse(msgs, "")   # بالتقريب: سريع، وأنت تشوفه وتعدّله قبل الحفظ
                tx = next(iter(got.values()), None)
                if not tx:
                    return self.error(422, "ما لقيت فيها عملية شراء أو مبلغ.")
                if req.get("category") in SPEND_CATS:
                    tx["category"] = req["category"]
                    tx["cat_user"] = True
                if req.get("merchant"):
                    tx["merchant"] = _norm(str(req["merchant"]))[:40]
                if not req.get("save"):
                    return self.reply(200, {"preview": spend_public_tx(d, tx)})
                spend_ingest(uid, msgs, "paste", parsed=got)
            if act in ("scan", "settings"):
                threading.Thread(target=spend_tick, args=(uid, True), daemon=True).start()
        d = spend_load(uid)
        if not d["status"].get("last") and d["settings"]["enabled"] and method == "GET":
            threading.Thread(target=spend_tick, args=(uid,), daemon=True).start()
        q = urllib.parse.parse_qs(urllib.parse.urlsplit(self.path).query)
        month = q.get("month", [""])[0]
        if not re.match(r"^\d{4}-\d{2}$", month):
            month = None
        s = spend_summary(d, month)
        y, m = [int(x) for x in s["month"].split("-")]
        a = time.mktime(datetime.date(y, m, 1).timetuple())
        b = time.mktime((datetime.date(y, m, 1) + datetime.timedelta(days=32)).replace(day=1).timetuple())
        txs = sorted((t for t in d["tx"].values() if a <= t["at"] < b), key=lambda t: -t["at"])[:300]
        return self.reply(200, {"summary": s, "tx": [spend_public_tx(d, t) for t in txs],
                                "settings": d["settings"], "categories": SPEND_CATS,
                                "cards": [dict(v, key=k) for k, v in sorted(d["cards"].items())],
                                "banks": [{"code": b0[0], "name": b0[1]} for b0 in BANKS],
                                "status": d["status"], "scanning": _SPEND_LOCK.locked(),
                                "subs": spend_subs(d)})

    def travel_api(self, u, method):
        if u["role"] != "owner":
            return self.error(403, "للمالك بس.")
        d = travel_load()
        if method == "POST":
            req = json.loads(self.body() or b"{}")
            act = req.get("action")
            if act == "save":
                for a in req.get("airlines") or []:
                    if isinstance(a, dict) and a.get("code") in AIRLINES:
                        d["airlines"][a["code"]] = {"member": re.sub(r"[^A-Za-z0-9]", "", str(a.get("member", "")))[:20]}
                if req.get("seat") in ("window", "aisle", "keep"):
                    d["seat"] = req["seat"]
                if "auto" in req:
                    d["auto"] = bool(req["auto"])
                if isinstance(req.get("contact"), dict):
                    c = req["contact"]
                    d["contact"] = {"email": str(c.get("email", ""))[:80].strip(), "phone": re.sub(r"[^0-9+]", "", str(c.get("phone", "")))[:16]}
            elif act == "passenger":
                p = req.get("passenger") or {}
                old = next((x for x in d["passengers"] if x["id"] == p.get("id")), None)
                x = clean_passenger(p, old)
                if not x["first"] or not x["last"]:
                    return self.error(400, "اكتب الاسم الأول والعائلة مثل الجواز.")
                if old:
                    d["passengers"] = [x if y["id"] == old["id"] else y for y in d["passengers"]]
                elif len(d["passengers"]) < 9:
                    d["passengers"].append(x)
            elif act == "passenger_delete":
                d["passengers"] = [x for x in d["passengers"] if x["id"] != req.get("id")]
            elif act == "passenger_primary":
                d["passengers"].sort(key=lambda x: x["id"] != req.get("id"))
            else:
                return self.error(400, "طلب غلط.")
            save(TRAVEL_FILE, d)
        return self.reply(200, dict(travel_public(d), flights=travel_flights(u["id"]), jobs=checkin_recent(),
                                    ready=os.path.exists(BROWSER_PY), has_key=bool(u.get("claude_key") or shared_claude_key())))

    def assist_api(self, u, method, path):
        """المساعد الخاص: الأماكن القريبة، المواعيد المهمة، التقاط سريع، الفواتير، البحث، القوائم، الرحلات."""
        uid, owner = u["id"], u["role"] == "owner"
        req = json.loads(self.body() or b"{}") if method == "POST" else {}
        sub = path[len("/gateway/assist/"):].strip("/")
        try:
            if sub == "places" and method == "POST":
                if not (owner or load(CONFIG, {}).get("places_family", True)):
                    return self.error(403, "الأماكن القريبة للمالك بس.")
                lat, lng = float(req["lat"]), float(req["lng"])
                q = _norm(str(req.get("q", "")))[:60] or "مقهى"
                ps = places_near(q, lat, lng, int(_num(req.get("radius")) or 3000), bool(req.get("open_now")))
                note = ""
                # «كوفي تيراميسو» ممكن يرجع مكان واحد بس. نكمّل بنوع المكان نفسه حولك
                base = places_base_query(q)
                if len(ps) < 3 and base and base != q:
                    seen = {p["name"] for p in ps}
                    more = [p for p in places_near(base, lat, lng, int(_num(req.get("radius")) or 3000), bool(req.get("open_now")))
                            if p["name"] not in seen]
                    if more:
                        for p in more:
                            p["broad"] = True
                        ps = (ps + more)[:8]
                        note = "ما لقيت أماكن كثيرة لـ«%s» بالاسم، فضفت %s قريبة. الأولى (بدون علامة) هي اللي تطابق طلبه أكثر." % (q, base)
                # المكان اللي اسمه فيه طلبك (مثل «Tiramisu by Sú» لـ«تيراميسو») يطلع أول
                words = [w for w in re.split(r"\s+", q.lower()) if len(w) >= 4]
                alias = {"تيراميسو": "tiramisu", "تراميسو": "tiramisu", "ترامسو": "tiramisu", "تيرامسو": "tiramisu",
                         "كنافة": "kunafa", "كنافه": "kunafa", "تشيز": "cheese", "كيك": "cake", "كوفي": "coffee"}
                words += [alias[w] for w in list(words) if w in alias]
                ps.sort(key=lambda p: not any(w in p["name"].lower() for w in words))   # sort ثابت: الباقي على ترتيبه
                ps = ps[:6]   # نفس اللي يطلع بطاقات في التطبيق، عشان الرد ما يرشّح مكان ما يشوفه المستخدم
                return self.reply(200, {"places": ps, "markdown": places_markdown(ps, q), "note": note})
            if sub == "expiry":
                if method == "POST":
                    act = req.get("action")
                    items = load(expiry_file(uid), [])
                    if act == "delete":
                        items = [x for x in items if x.get("id") != str(req.get("id", ""))]
                    else:
                        e = expiry_clean(req.get("item") or {})
                        if not e:
                            return self.error(400, "اكتب الاسم والتاريخ.")
                        items = [x for x in items if x.get("id") != e["id"]] + [e]
                    save(expiry_file(uid), items[-100:])
                return self.reply(200, {"items": expiry_list(uid)})
            if sub == "capture" and method == "POST":
                text = _norm(str(req.get("text", "")))
                if len(text) < 3:
                    return self.error(400, "قل أو اكتب شي.")
                acts = capture_parse(uid, text)
                if not owner:
                    acts = [a for a in acts if a["type"] != "spend"]   # المصروف للمالك بس
                return self.reply(200, {"actions": acts})
            if sub == "capture/save" and method == "POST":
                acts = [a for a in (req.get("actions") or []) if isinstance(a, dict)]
                if not owner:
                    acts = [a for a in acts if a.get("type") != "spend"]
                return self.reply(200, {"done": capture_save(uid, acts)})
            if sub == "receipt" and method == "POST":
                if not owner:
                    return self.error(403, "المصروف للمالك بس.")
                img = re.sub(r"^data:image/\w+;base64,", "", str(req.get("image", "")))
                if len(img) < 1000 or len(img) > 12_000_000:
                    return self.error(400, "الصورة ما وصلت.")
                return self.reply(200, {"receipt": receipt_read(img)})
            if sub == "receipt/save" and method == "POST":
                if not owner:
                    return self.error(403, "المصروف للمالك بس.")
                r = req.get("receipt") or {}
                total = _num(r.get("total"))
                if total <= 0:
                    return self.error(400, "المبلغ ناقص.")
                res = spend_add_manual(uid, _norm(str(r.get("merchant", "")))[:40] or "فاتورة", total, r.get("category", ""),
                                       at=int(_num(r.get("at")) or time.time()), src="receipt",
                                       note="، ".join(str(x) for x in (r.get("items") or [])[:10]), card=str(r.get("card", ""))[-4:],
                                       extra={"vat": round(_num(r.get("vat")), 2), "receipt": True})
                return self.reply(200, res)
            if sub == "search" and method == "POST":
                q = _norm(str(req.get("q", "")))
                if len(q) < 2:
                    return self.error(400, "وش تدوّر؟")
                return self.reply(200, search_all(uid, q))
            if sub == "lists":
                if method == "POST":
                    act, lid, iid = req.get("action"), str(req.get("list", "")), str(req.get("item", ""))

                    def fn(ls):
                        l = next((x for x in ls if x["id"] == lid and _list_visible(x, uid)), None)
                        if act == "new_list":
                            name = _norm(str(req.get("name", "")))[:40]
                            if name:
                                ls.append({"id": secrets.token_hex(4), "name": name, "owner": uid,
                                           "shared": bool(req.get("shared", True)), "items": []})
                        elif l and act == "toggle":
                            for i in l["items"]:
                                if i["id"] == iid:
                                    i["done"], i["done_by"] = not i.get("done"), uid
                        elif l and act == "delete_item":
                            l["items"] = [i for i in l["items"] if i["id"] != iid]
                        elif l and act == "clear_done":
                            l["items"] = [i for i in l["items"] if not i.get("done")]
                        elif l and act == "delete_list" and l.get("owner") == uid:
                            ls.remove(l)
                    if act == "add_item":
                        name = next((x["name"] for x in load(LISTS_FILE, []) if x["id"] == lid), str(req.get("name", "البيت")))
                        lists_item_add(uid, name, str(req.get("text", "")))
                    else:
                        _lists_edit(fn)
                return self.reply(200, {"lists": lists_get(uid)})
            if sub == "trips" and method == "GET":
                return self.reply(200, {"trips": trips_cards(uid) if owner else []})
            if sub == "brief" and method == "GET":
                return self.reply(200, {"parts": [{"title": a, "sub": b, "icon": i} for a, b, i in brief_parts(uid)]})
        except ValueError as e:
            return self.error(400, str(e))
        except (KeyError, TypeError):
            return self.error(400, "الطلب ناقص.")
        except urllib.error.HTTPError as e:
            return self.error(502, "الخدمة ردت بخطأ (%s)." % e.code)
        return self.error(404, "مو موجود.")

    def dine_api(self, u, method):
        if u["role"] != "owner":
            return self.error(403, "للمالك بس.")
        if method == "GET":
            q = urllib.parse.parse_qs(urllib.parse.urlsplit(self.path).query)
            j = checkin_get(q.get("id", [""])[0])
            return self.reply(200, dine_public(j)) if j else self.error(404, "ما لقيته.")
        req = json.loads(self.body() or b"{}")
        act = req.get("action")
        if act == "start":
            text = _norm(str(req.get("request", "")))
            if len(text) < 4:
                return self.error(400, "وش تبي تحجز؟")
            try:
                job = dine_start(u["id"], text, str(req.get("conversation", ""))[:40])
            except ValueError as e:
                return self.error(400, str(e))
            return self.reply(200, dine_public(job))
        with CHECKIN_LOCK:
            job = CHECKIN_JOBS.get(str(req.get("id", "")))
        if not job:
            return self.error(404, "الحجز هذا خلص أو مو موجود.")
        if act == "pick":
            opts = (job.get("options") or {}).get("places") or []
            try:
                i = int(req.get("place", -1))
                p = opts[i]
            except (ValueError, IndexError, TypeError):
                return self.error(400, "اختر مكان.")
            t = str(req.get("time", ""))[:5]
            if t not in p["times"]:
                return self.error(400, "اختر وقت من الأوقات المتاحة.")
            job["pick"] = {"place": i, "time": t, "party": max(1, min(int(req.get("party") or 2), 20)),
                           "seating": _norm(str(req.get("seating", "")))[:30], "note": _norm(str(req.get("note", "")))[:160]}
            job["event"].set()
        elif act == "stop":
            job["stop"] = True
            job["event"].set()
        elif act in ("otp", "answer"):
            ans = str(req.get("code" if act == "otp" else "answer", "")).strip()[:60]
            if not ans:
                return self.error(400, "اكتب الرد.")
            job["answer"] = ans
            job["event"].set()
        else:
            return self.error(400, "طلب غلط.")
        return self.reply(200, dine_public(job))

    def checkin_api(self, u, method, path):
        if u["role"] != "owner":
            return self.error(403, "للمالك بس.")
        q = urllib.parse.parse_qs(urllib.parse.urlsplit(self.path).query)
        if path == "/gateway/checkin/file" and method == "GET":
            jid, name = q.get("id", [""])[0], q.get("name", [""])[0]
            if not re.match(r"^[a-f0-9]{8,16}$", jid) or not re.match(r"^(step-\d{1,3}\.jpg|boarding\.(jpg|pdf|pkpass))$", name):
                return self.error(400, "ملف غلط.")
            fp = os.path.join(checkin_dir(jid), name)
            if not os.path.exists(fp):
                return self.error(404, "الملف مو موجود.")
            with open(fp, "rb") as f:
                data = f.read()
            ctype = {"jpg": "image/jpeg", "pdf": "application/pdf", "pkpass": "application/vnd.apple.pkpass"}[name.rsplit(".", 1)[1]]
            self.send_response(200)
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if method == "GET":
            jid = q.get("id", [""])[0]
            if not jid:
                return self.reply(200, {"jobs": checkin_recent()})
            j = checkin_get(jid)
            return self.reply(200, checkin_public(j)) if j else self.error(404, "ما لقيته.")
        if method != "POST":
            return self.error(405, "طلب غلط.")
        req = json.loads(self.body() or b"{}")
        act = req.get("action")
        if act == "start":
            seat = req.get("seat") if req.get("seat") in ("window", "aisle", "keep") else "window"
            d = travel_load()
            pax = [x for x in (req.get("passengers") or []) if isinstance(x, str)][:9] or [p["id"] for p in d["passengers"][:1]]
            booking, title = None, ""
            airline = str(req.get("airline", "")).upper()
            pnr = re.sub(r"[^A-Z0-9]", "", str(req.get("pnr", "")).upper())
            if req.get("booking"):
                b = next((x for x in load(_mem_file(u["id"], "bookings"), []) if x.get("id") == req["booking"]), None)
                if not b:
                    return self.error(404, "ما لقيت الرحلة.")
                booking, title = b["id"], b.get("title", "")
                airline = airline_of(b.get("flight")) or airline
                pnr = pnr or re.sub(r"[^A-Z0-9]", "", str(b.get("ref", "")).upper())
            if airline not in AIRLINES:
                return self.error(400, "الشركة هذي مو مدعومة للحين.")
            if not PNR_RE.match(pnr):
                return self.error(400, "رقم الحجز غلط. ستة حروف وأرقام مثل AB12CD.")
            last = re.sub(r"[^A-Za-z \-]", "", str(req.get("last", ""))).strip().upper()[:30]
            try:
                job = checkin_start(u["id"], airline, pnr, last, seat, pax, booking=booking, title=title)
            except ValueError as e:
                return self.error(400, str(e))
            return self.reply(200, checkin_public(job))
        with CHECKIN_LOCK:
            job = CHECKIN_JOBS.get(str(req.get("id", "")))
        if not job:
            return self.error(404, "التشيك إن هذا خلص أو مو موجود.")
        if act == "stop":
            job["stop"] = True
            job["event"].set()
        elif act in ("otp", "answer"):
            ans = str(req.get("code" if act == "otp" else "answer", "")).strip()[:60]
            if not ans:
                return self.error(400, "اكتب الرد.")
            job["answer"] = ans
            job["event"].set()
        else:
            return self.error(400, "طلب غلط.")
        return self.reply(200, checkin_public(job))

    def skills_api(self, u, method):
        owner = u["role"] == "owner"
        if method == "GET":
            lst = [x for x in skills_all() if owner or (x.get("enabled") and x.get("audience") == "all")]
            q = urllib.parse.parse_qs(urllib.parse.urlsplit(self.path).query)
            if q.get("id"):
                x = next((s for s in lst if s["id"] == q["id"][0]), None)
                if not x:
                    return self.error(404, "ما لقيت المهارة.")
                return self.reply(200, dict(skill_public(x, owner), body=skill_body(x["id"])))
            return self.reply(200, {"skills": [skill_public(x, owner) for x in lst]})
        if not owner:
            return self.error(403, "المهارات يضيفها المالك بس.")
        req = json.loads(self.body() or b"{}") if method in ("POST", "DELETE") else {}
        if method == "DELETE":
            sid = str(req.get("id", ""))
            lst = skills_all()
            if not any(x["id"] == sid for x in lst):
                return self.error(404, "ما لقيت المهارة.")
            save(SKILLS_FILE, [x for x in lst if x["id"] != sid])
            shutil.rmtree(os.path.join(SKILLS_DIR, os.path.basename(sid)), ignore_errors=True)
            return self.reply(200, {"skills": [skill_public(x, True) for x in skills_all()]})
        action = req.get("action")
        if action == "preview":
            try:
                if req.get("url"):
                    found, source = skill_from_url(str(req["url"]))
                elif req.get("file"):
                    raw = base64.b64decode(req["file"])
                    found = _skill_found(_zip_files(raw)) if raw[:2] == b"PK" else _skill_found({"SKILL.md": raw})
                    source = ""
                elif req.get("text"):
                    t = str(req["text"])
                    if not t.lstrip().startswith("---"):
                        nm = str(req.get("name") or "مهارة جديدة")[:80]
                        t = "---\nname: %s\ndescription: %s\n---\n%s" % (nm, str(req.get("description") or "")[:300], t)
                    found, source = _skill_found({"SKILL.md": t.encode()}), ""
                else:
                    return self.error(400, "ما فيه شي أقرأه.")
            except urllib.error.HTTPError as e:
                return self.error(422, "GitHub رد بـ %d. تأكد إن الرابط صحيح والمستودع عام." % e.code)
            except (ValueError, zipfile.BadZipFile, OSError) as e:
                return self.error(422, "ما قدرت أقرأ المهارة: %s" % e)
            if not found:
                return self.error(422, "ما لقيت ملف SKILL.md.")
            token = secrets.token_hex(8)
            for k in [k for k, v in SKILL_PENDING.items() if time.time() - v["at"] > 1800]:
                SKILL_PENDING.pop(k, None)
            SKILL_PENDING[token] = {"found": found, "source": source, "at": time.time()}
            names = {x["name"] for x in skills_all()}
            return self.reply(200, {"token": token, "source": source, "skills": [
                {"index": i, "name": f["name"], "description": f["description"], "preview": f["body"][:600],
                 "lines": f["lines"], "scripts": f["scripts"], "files": len(f["files"]), "exists": f["name"] in names,
                 "long": len(f["body"]) > SKILL_MAX_BODY} for i, f in enumerate(found)]})
        if action == "install":
            p = SKILL_PENDING.pop(str(req.get("token", "")), None)
            if not p:
                return self.error(410, "انتهت المعاينة. أضفها من جديد.")
            pick = req.get("indexes")
            chosen = [f for i, f in enumerate(p["found"]) if pick is None or i in pick]
            recs = [skill_install(f, p["source"], str(req.get("audience", "owner")), u["id"]) for f in chosen]
            return self.reply(200, {"installed": [skill_public(r, True) for r in recs],
                                    "skills": [skill_public(x, True) for x in skills_all()]})
        if action in ("toggle", "audience"):
            lst = skills_all()
            for x in lst:
                if x["id"] == req.get("id"):
                    if action == "toggle":
                        x["enabled"] = bool(req.get("enabled"))
                    else:
                        x["audience"] = "all" if req.get("audience") == "all" else "owner"
            save(SKILLS_FILE, lst)
            return self.reply(200, {"skills": [skill_public(x, True) for x in lst]})
        if action == "update":
            x = next((s for s in skills_all() if s["id"] == req.get("id")), None)
            if not x or not x.get("source"):
                return self.error(400, "هالمهارة ما لها رابط أحدّثها منه.")
            try:
                found, source = skill_from_url("https://" + x["source"])
            except Exception as e:
                return self.error(422, "ما قدرت أحدّثها: %s" % e)
            f = next((f for f in found if f["name"] == x["name"]), found[0] if len(found) == 1 else None)
            if not f:
                return self.error(422, "ما لقيت المهارة في الرابط.")
            same = hashlib.sha256(f["body"].encode()).hexdigest()[:16] == x.get("hash")
            rec = skill_install(f, x["source"], x.get("audience", "owner"), u["id"])
            return self.reply(200, {"changed": not same, "skill": skill_public(rec, True)})
        return self.error(400, "طلب غير معروف.")

    def readlater_api(self, u, method):
        if not has(u, "chat"):
            return self.error(403, "ما عندك صلاحية.")
        if method == "POST":
            req = json.loads(self.body() or b"{}")
            if not (req.get("url") or req.get("text")):
                return self.error(400, "ما فيه شي أحفظه.")
            n = readlater_add(u["id"], req)
            return self.reply(200, {"count": n})
        return self.reply(200, {"items": [{k: v for k, v in x.items() if k != "text"} for x in load(_mem_file(u["id"], "readlater"), [])]})

    def eta_api(self, u):
        """وقت الطريق من موقعك الحين (التطبيق يرسله) لحجز أو عنوان."""
        req = json.loads(self.body() or b"{}")
        try:
            origin = (float(req["lat"]), float(req["lng"]))
        except (KeyError, TypeError, ValueError):
            return self.error(400, "الموقع غلط.")
        b = next((x for x in load(_mem_file(u["id"], "bookings"), []) if x["id"] == str(req.get("booking", ""))), None)
        dest = booking_dest(u["id"], b) if b else str(req.get("dest", ""))[:200]
        if not dest:
            return self.error(400, "ما أعرف وين المكان.")
        mins, src = eta_minutes(origin, dest)
        if mins is None:
            return self.error(422, src)
        out = {"minutes": mins, "source": src, "map_url": maps_url(dest)}
        if b:
            st = booking_start(u["id"], b)
            if st > 0:
                out["leave_at"] = int(st - booking_buffer(b) * 60 - mins * 60 - 5 * 60)
                out["buffer"] = booking_buffer(b)
        return self.reply(200, out)

    # ── «حط موعد مع سالم الأحد ٨ المسا»: يفهم الموعد، والجوال يضيفه لتقويمه بعد ما تأكد ──
    def calendar_parse(self, u):
        if not has(u, "chat"):
            return self.error(403, "ما عندك صلاحية.")
        req = json.loads(self.body() or b"{}")
        text = str(req.get("text", "")).strip()[:600]
        model = pick_local_model(str(req.get("model") or u.get("last_model", "")))
        if not text or not model:
            return self.error(400, "يحتاج موديل محلي.")
        now_dt = datetime.datetime.now()
        prompt = (CAL_PARSE_PROMPT.replace("{today}", now_dt.date().isoformat())
                  .replace("{weekday}", DAYS_AR[(now_dt.weekday() + 1) % 7]).replace("{now}", now_dt.strftime("%H:%M"))
                  .replace("{text}", text))
        try:
            out = ask_json(model, prompt, timeout=120)
        except Exception as e:
            return self.error(502, "ما قدرت أفهم الموعد: %s" % e)
        title = _norm(out.get("title", ""))[:120]
        try:
            start = datetime.datetime.strptime(str(out.get("start", ""))[:16], "%Y-%m-%dT%H:%M")
        except ValueError:
            return self.error(422, "ما فهمت متى الموعد.")
        try:
            end = datetime.datetime.strptime(str(out.get("end", ""))[:16], "%Y-%m-%dT%H:%M")
        except ValueError:
            end = None
        all_day = bool(out.get("all_day"))
        if not end or end <= start:
            end = start + (datetime.timedelta(days=1) if all_day else datetime.timedelta(hours=1))
        return self.reply(200, {"title": title or "موعد", "start": start.strftime("%Y-%m-%dT%H:%M"),
                                "end": end.strftime("%Y-%m-%dT%H:%M"), "all_day": all_day,
                                "location": _norm(out.get("location", ""))[:120],
                                "notes": _norm(out.get("notes", ""))[:300]})

    # ── أدوات السيرفرات: المساعد يشغّل أوامر قراءة على سيرفراتك (SSH)، وأي تغيير يحتاج تأكيد ──
    def servers_api(self, u, method, path):
        if u["role"] != "owner":
            return self.error(403, "للمالك بس.")
        parts = [p for p in path.split("/")[3:] if p]
        cfg = load(CONFIG, {})
        servers = cfg.get("servers", [])
        if not parts and method == "GET":
            return self.reply(200, {"servers": servers, "pubkey": ssh_pubkey()})
        if not parts and method == "POST":
            req = json.loads(self.body() or b"{}")
            sv = clean_server(req)
            if not sv:
                return self.error(400, "الاسم والعنوان مطلوبة.")
            with LOCK:
                cfg = load(CONFIG, {})
                lst = [x for x in cfg.get("servers", []) if x["id"] != sv["id"]]
                if len(lst) >= 20:
                    return self.error(400, "وصلت الحد (20 سيرفر).")
                lst.append(sv)
                cfg["servers"] = lst
                save(CONFIG, cfg)
            return self.reply(200, {"servers": lst, "pubkey": ssh_pubkey()})
        if parts == ["ask"] and method == "POST":
            req = json.loads(self.body() or b"{}")
            q = str(req.get("question", "")).strip()[:1500]
            model = pick_local_model(str(req.get("model") or u.get("last_model", "")))
            if not q or not model:
                return self.error(400, "يحتاج سؤال وموديل محلي.")
            if not servers:
                return self.error(400, "ما فيه سيرفرات. أضفها من الإعدادات ← السيرفرات.")
            return self.reply(200, servers_ask(u["id"], q, model, servers))
        if parts == ["confirm"] and method == "POST":
            req = json.loads(self.body() or b"{}")
            pend = SERVER_PENDING.pop(str(req.get("id", "")), None)
            if pend and pend.get("ttl", 900) > 900:
                _save_pending()
            if not pend or pend["uid"] != u["id"] or time.time() - pend["at"] > pend.get("ttl", 900):
                return self.error(410, "انتهى وقت التأكيد. اطلبها مرة ثانية.")
            sv = next((x for x in servers if x["id"] == pend["server"]), None)
            if req.get("remind") and pend.get("kind") == "reboot" and sv:
                # «ذكّرني الليل»: الأمر يبقى ينتظر، والتذكير يجيك الليل
                pend["ttl"] = max(pend.get("ttl", 900), int(time.time() - pend["at"]) + 2 * 86400)
                SERVER_PENDING[str(req.get("id"))] = pend
                _save_pending()
                at = reboot_remind_at()
                due = [x for x in load(REBOOT_REMIND_FILE, []) if x.get("server_id") != sv["id"]]
                due.append({"uid": u["id"], "server": sv["name"], "server_id": sv["id"], "at": int(at.timestamp())})
                save(REBOOT_REMIND_FILE, due)
                return self.reply(200, {"ran": [], "remind_at": int(at.timestamp())})
            if req.get("cancel"):
                return self.reply(200, {"cancelled": True})
            if not sv:
                return self.error(404, "السيرفر مو موجود.")
            if pend.get("kind") == "reboot":
                # الاتصال ينقطع مع الريبوت: هذا متوقع، والمتابعة بالخلفية
                out = ssh_run(sv, pend["command"], timeout=20)
                low = out["output"].lower()
                if out["ok"] or "closed" in low or "reset" in low or "ما قدرت أوصل" in out["output"] or "طوّل" in out["output"]:
                    if "password is required" in low or "sudo:" in low:
                        out = {"ok": False, "output": "sudo يطلب كلمة مرور. أضف للمستخدم %s في sudoers: NOPASSWD: /usr/bin/systemctl reboot"
                               % sv.get("user", "mosaadi")}
                    else:
                        out = {"ok": True, "output": "بدأ الريبوت. بتابعه وأقولك لما يرجع."}
                        threading.Thread(target=reboot_follow, args=(u["id"], sv, pend), daemon=True).start()
                due = [x for x in load(REBOOT_REMIND_FILE, []) if x.get("server_id") != sv["id"]]
                save(REBOOT_REMIND_FILE, due)
                return self.reply(200, {"ran": [dict(out, server=sv["name"], command=pend["command"], write=True)]})
            out = ssh_run(sv, pend["command"], timeout=300)
            if out["ok"] and "apt-get" in pend["command"] and reboot_task(u["id"]):
                # بعد تحديث النظام: لو صار يحتاج ريبوت، يطلع لك زره في «سيرفرات تحتاج ريبوت»
                chk = ssh_run(sv, "test -f /var/run/reboot-required && echo REQ", timeout=15)
                if "REQ" in chk["output"]:
                    out["output"] = (out["output"] + "\n\n⟳ يحتاج ريبوت: افتح «سيرفرات تحتاج ريبوت».")[-4000:]
                    threading.Thread(target=run_reboot, args=(u["id"], reboot_task(u["id"])), daemon=True).start()
            return self.reply(200, {"ran": [dict(out, server=sv["name"], command=pend["command"], write=True)]})
        sid = re.sub(r"[^0-9a-f]", "", parts[0]) if parts else ""
        sv = next((x for x in servers if x["id"] == sid), None)
        if not sv:
            return self.error(404, "السيرفر مو موجود.")
        if len(parts) == 1 and method == "DELETE":
            with LOCK:
                cfg = load(CONFIG, {})
                cfg["servers"] = [x for x in cfg.get("servers", []) if x["id"] != sid]
                save(CONFIG, cfg)
            return self.reply(200, {"servers": cfg["servers"], "pubkey": ssh_pubkey()})
        if parts[1:] == ["test"] and method == "POST":
            return self.reply(200, ssh_run(sv, "uptime", timeout=20))
        return self.error(404, "مو موجود.")

    # ── سماع الفيديو: ينزّل فيديو التغريدة ويسمعه (Whisper) ويشوف لقطات منه ──
    def video_api(self, u, method, path):
        if not has(u, "chat"):
            return self.error(403, "ما عندك صلاحية.")
        if method == "GET" and path == "/gateway/video":
            return self.reply(200, {"available": bool(whisper_python()), "ffmpeg": bool(tool_path("ffmpeg"))})
        if method == "GET":
            job = VIDEO_JOBS.get(path.rsplit("/", 1)[-1])
            if not job:
                return self.error(404, "ما لقيت الطلب.")
            return self.reply(200, video_public(job))
        if method != "POST":
            return self.error(405, "طريقة غلط.")
        req = json.loads(self.body() or b"{}")
        url = str(req.get("url", "")).strip()
        if not re.match(r"^https?://\S+$", url):
            return self.error(400, "الرابط غلط.")
        if u["role"] != "owner" and not public_url_ok(url):
            return self.error(400, "الرابط لموقع داخلي.")   # الأعضاء: مواقع عامة بس
        return self.reply(200, video_public(start_video(url)))

    # ── مقطع صوتي أو فيديو من الجوال (فويس واتساب، mp3، تسجيل…): Whisper يسمعه ──
    def audio_upload(self, u):
        if not has(u, "chat"):
            return self.error(403, "ما عندك صلاحية.")
        n = int(self.headers.get("Content-Length") or 0)
        if n <= 0:
            return self.error(400, "الملف فاضي.")
        if n > MEDIA_MAX_UPLOAD:
            return self.error(413, "الملف كبير مرة (الحد %d MB)." % (MEDIA_MAX_UPLOAD // (1024 * 1024)))
        name = urllib.parse.unquote(self.headers.get("X-Filename", "") or "audio")[:120]
        ext = (os.path.splitext(name)[1] or ".bin").lower()[:8]
        if not re.match(r"^\.[a-z0-9]+$", ext):
            ext = ".bin"
        os.makedirs(MEMDIR, exist_ok=True)
        digest = hashlib.sha1()
        tmp = os.path.join(MEMDIR, "upload-%s%s" % (secrets.token_hex(8), ext))
        left = n
        with open(tmp, "wb") as f:
            while left > 0:
                chunk = self.rfile.read(min(left, 1 << 20))
                if not chunk:
                    break
                digest.update(chunk)
                f.write(chunk)
                left -= len(chunk)
        if left > 0:
            os.remove(tmp)
            return self.error(400, "الملف ما وصل كامل.")
        return self.reply(200, video_public(start_file(tmp, digest.hexdigest()[:16], name)))

    # ── صوت القراءة الطبيعي: يمرّر لخادم الصوت على الماك (mac-setup/tts) ──
    def tts_api(self, u, method):
        if not has(u, "chat"):
            return self.error(403, "ما عندك صلاحية.")
        base = load(CONFIG, {}).get("upstreams", {}).get("tts", "http://127.0.0.1:11610").rstrip("/")
        try:
            if method == "GET":
                with urllib.request.urlopen(base + "/", timeout=3) as r:
                    st = json.loads(r.read() or b"{}")
                return self.reply(200, {"available": bool(st.get("ready")), "loading": not st.get("ready")})
            req = urllib.request.Request(base + "/tts", data=self.body(), method="POST",
                                         headers={"Content-Type": "application/json"})
            with urllib.request.urlopen(req, timeout=120) as r:
                data = r.read()
        except urllib.error.HTTPError as e:
            return self.error(e.code, "صوت الماك: %s" % (e.read()[:200].decode("utf-8", "ignore") or e.reason))
        except Exception:
            if method == "GET":
                return self.reply(200, {"available": False, "loading": False})
            return self.error(503, "صوت الماك مو شغّال. ركّبه بسكربت install-tts.sh")
        self.send_response(200)
        self.send_header("Content-Type", "audio/wav")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    # ── تنزيل موديل: يكمّل على الماك حتى لو الجوال انقطع، ولو رجعت تشوف نفس التقدّم ──
    def pull_stream(self, upstream, data):
        model = str(json.loads(data or b"{}").get("model") or json.loads(data or b"{}").get("name") or "").strip()
        if not model:
            return self.error(400, "اسم الموديل فاضي.")
        p = start_pull(upstream, model)
        self.send_response(200)
        self.send_header("Content-Type", "application/x-ndjson")
        self.send_header("Transfer-Encoding", "chunked")
        self.end_headers()
        i = 0
        try:
            while True:
                with p["cond"]:
                    p["cond"].wait_for(lambda: len(p["lines"]) > i or p["done"], timeout=20)
                    new = p["lines"][i:]
                    i += len(new)
                    finished = p["done"] and i >= len(p["lines"])
                    # الخط القديم ما يهم: نرسل آخر سطر بس (يكفي للتقدّم)
                    if len(new) > 1:
                        new = new[-1:]
                for line in new:
                    self.wfile.write(b"%x\r\n%s\r\n" % (len(line), line))
                self.wfile.flush()
                if finished:
                    break
            self.wfile.write(b"0\r\n\r\n")
            self.wfile.flush()
        except OSError:
            pass   # الجوال راح: التنزيل مكمّل بالخلفية

    # ── توليد الصور على الماك (Ollama، تجريبي) ──
    def image_settings_api(self, u, method):
        cfg = image_cfg()
        if method == "POST":
            if u["role"] != "owner":
                return self.error(403, "الإعدادات لصاحب البوابة بس.")
            req = json.loads(self.body() or b"{}")
            if req.get("model") in IMAGE_MODELS:
                cfg["model"] = req["model"]
            if isinstance(req.get("family"), bool):
                cfg["family"] = req["family"]
            if req.get("size") in IMAGE_SIZES:
                cfg["size"] = req["size"]
            with LOCK:
                c = load(CONFIG, {})
                c["imagegen"] = cfg
                save(CONFIG, c)
        installed = image_installed()
        return self.reply(200, dict(cfg, installed=installed,
                                    allowed=u["role"] == "owner" or cfg.get("family", False),
                                    models=[{"id": k, "name": v[0], "note": v[1], "installed": k in installed}
                                            for k, v in IMAGE_MODELS.items()]))

    def image_api(self, u, method, path):
        """الرسم شغلة على الماك: الجوال ياخذ رقمها ويسأل عنها كل ثانيتين.
        لو طلعت من التطبيق أو انقطع النت، الرسم يكمّل والصورة تنتظرك."""
        if method == "GET":
            jid = path.rsplit("/", 1)[-1]
            job = IMG_JOBS.get(jid)
            if not job or job["user"] != u["id"]:
                return self.error(404, "الرسمة مو موجودة (يمكن البوابة أعادت التشغيل).")
            return self.reply(200, {k: v for k, v in job.items() if k != "user"})
        cfg = image_cfg()
        if u["role"] != "owner" and not cfg.get("family"):
            return self.error(403, "الرسم لصاحب البوابة بس. يقدر يفتحه للعائلة من الإعدادات.")
        req = json.loads(self.body() or b"{}")
        prompt = str(req.get("prompt") or "").strip()[:1500]
        if not prompt:
            return self.error(400, "وش تبي أرسم؟")
        if req.get("image"):
            return self.error(400, "تعديل الصور للحين مو متوفر. اكتب وصف كامل للصورة اللي تبيها وأرسمها من جديد.")
        bin_ = mflux_bin()
        if not bin_:
            return self.error(409, "الرسم يحتاج mflux على الماك. ثبّته بالطرفية: uv tool install mflux (الخطوات في MAC-STUDIO.md)")
        if u["role"] != "owner" and not image_prompt_ok(prompt):
            return self.error(400, "ما أقدر أرسم هالطلب.")
        w, h = IMAGE_SIZES.get(req.get("size") or cfg["size"], IMAGE_SIZES["square"])
        jid = secrets.token_hex(8)
        conv = re.sub(r"[^0-9A-Za-z_-]", "", str(req.get("conversation") or ""))[:40]
        job = {"user": u["id"], "id": jid, "status": "يرسم", "step": 0, "total": 0, "done": False,
               "image": None, "error": None, "model": IMAGE_MODELS[cfg["model"]][0], "w": w, "h": h,
               "secs": 0, "started": time.time()}
        IMG_JOBS[jid] = job
        for k, j in list(IMG_JOBS.items()):   # نخلّي الردود ساعة بس
            if time.time() - j["started"] > 3600:
                IMG_JOBS.pop(k, None)
        uid = u["id"]

        def worker():
            tmp = os.path.join(tempfile.gettempdir(), "mosaadi-img-%s.png" % jid)
            try:
                with IMG_LOCK:   # صورة وحدة بنفس الوقت (الذاكرة)
                    en_ = image_prompt_en(prompt)
                    # نسخ mflux تختلف: نجرب الموديل المضغوط من Hugging Face، وإلا النسخة الرسمية مع ضغط 4-bit.
                    # اللي يشتغل ننحفظه عشان المرة الجاية نبدأ فيه
                    variants = [["--model", MFLUX_REPO], ["--model", "flux2-klein-4b", "--quantize", "4"]]
                    ok_i = int(load(CONFIG, {}).get("imagegen", {}).get("mflux_variant", 0) or 0)
                    order = [ok_i] + [i for i in range(len(variants)) if i != ok_i]
                    last_err = ""
                    for vi in order:
                        cmd = [bin_] + variants[vi] + ["--low-ram", "--prompt", en_, "--steps", "4",
                                                       "--width", str(w), "--height", str(h), "--output", tmp]
                        if isinstance(req.get("seed"), int):
                            cmd += ["--seed", str(req["seed"])]
                        p_ = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
                                              env=dict(os.environ, PATH=os.environ.get("PATH", "") + ":/opt/homebrew/bin:/usr/local/bin"))
                        tail, buf = [], b""
                        while True:
                            ch = p_.stderr.read(256)
                            if not ch:
                                break
                            buf += ch
                            parts = re.split(rb"[\r\n]", buf)
                            buf = parts.pop()
                            for part in parts:
                                line = part.decode("utf-8", "replace").strip()
                                if not line:
                                    continue
                                tail = (tail + [line])[-6:]
                                m_ = re.search(r"(\d+)/(\d+)", line)
                                if m_ and 0 < int(m_.group(2)) <= 200:
                                    job.update(step=int(m_.group(1)), total=int(m_.group(2)))
                        rc = p_.wait(timeout=1800)
                        if rc == 0 and os.path.exists(tmp):
                            if vi != ok_i:
                                with LOCK:
                                    c = load(CONFIG, {})
                                    c.setdefault("imagegen", {})["mflux_variant"] = vi
                                    save(CONFIG, c)
                            break
                        last_err = "mflux وقف (%s): %s" % (rc, " | ".join(tail[-2:])[:200])
                        sys.stderr.write("image: %s\n" % last_err)
                    else:
                        raise RuntimeError(last_err or "mflux ما رسم")
                    with open(tmp, "rb") as f:
                        job["image"] = base64.b64encode(f.read()).decode()
            except Exception as e:
                job["error"] = "ما قدرت أرسم: %s" % str(e)[:200]
                sys.stderr.write("image: %s\n" % e)
            finally:
                job["secs"] = round(time.time() - job["started"], 1)
                job["done"] = True
                try:
                    os.remove(tmp)
                except OSError:
                    pass
                if job["image"]:
                    # يفتح نفس المحادثة لما تضغط التنبيه
                    send_push(uid, "الصورة جاهزة", prompt[:80],
                              {"conversation": conv} if conv else {"open": "chat"})

        threading.Thread(target=worker, daemon=True).start()
        return self.reply(200, {"id": jid})

    # ── الرد يشتغل على الماك حتى لو الجوال انقطع (يطلع من التطبيق، تتغيّر الشبكة…) ──
    def chat_job(self, u, upstream, data):
        title = urllib.parse.unquote(self.headers.get("X-Chat-Title", ""))[:80]
        job = Job(u["id"], title, self.headers.get("X-Conversation", "")[:64])
        job.temporary = self.headers.get("X-Temporary") == "1"
        # الجهاز اللي سأل (بصمة رمز التنبيه): تنبيه «الرد جاهز» يروح له بس، مو لكل أجهزتك
        job.device = re.sub(r"[^0-9a-f]", "", self.headers.get("X-Device", "").lower())[:32]
        try:
            msgs = json.loads(data).get("messages") or []
            last = next((m for m in reversed(msgs) if m.get("role") == "user"), {})
            job.question = last.get("content") if isinstance(last.get("content"), str) else ""
        except (ValueError, AttributeError):
            job.question = ""
        with JOBS_LOCK:
            for jid in [k for k, j in JOBS.items()
                        if time.time() - j.created > (JOB_TTL_TEMP if j.temporary else JOB_TTL)]:
                JOBS.pop(jid, None)
            JOBS[job.id] = job
        threading.Thread(target=job.run, args=(upstream, data), daemon=True).start()
        with job.cond:
            job.cond.wait_for(lambda: job.status is not None or job.done, timeout=600)
        self.send_response(job.status or 502)
        self.send_header("Content-Type", "application/x-ndjson")
        self.send_header("X-Job-Id", job.id)
        if getattr(self, "skill_used", None):
            self.send_header("X-Skill", urllib.parse.quote(self.skill_used))
        self.send_header("Transfer-Encoding", "chunked")
        self.end_headers()
        i = 0
        try:
            while True:
                with job.cond:
                    job.cond.wait_for(lambda: len(job.lines) > i or job.done, timeout=30)
                    new = job.lines[i:]
                    i += len(new)
                    finished = job.done and i >= len(job.lines)
                for line in new:
                    self.wfile.write(b"%x\r\n%s\r\n" % (len(line), line))
                self.wfile.flush()
                if finished:
                    break
            self.wfile.write(b"0\r\n\r\n")
            self.wfile.flush()
            if job.temporary:
                job.forget()   # محادثة مؤقتة: وصل الرد كامل، فما نخلي منه نسخة
        except OSError:
            if self.headers.get("X-Keep-Running") != "1":
                job.cancel()      # تطبيق قديم: الانقطاع معناه «أوقف» زي قبل
                return
            job.detached = True   # الجوال راح: الرد يكمّل، ولما يخلص ينرسل تنبيه
            if job.done:
                job.after_done()

    def job_find(self, u):
        """آخر رد لمحادثة (بعد وقت سؤالك): لو التطبيق ضيّع الرد وهو بالخلفية، يرجّعه من هنا."""
        q = urllib.parse.parse_qs(urllib.parse.urlsplit(self.path).query)
        conv = (q.get("conversation") or [""])[0][:64]
        try:
            since = float((q.get("since") or ["0"])[0])
        except ValueError:
            since = 0.0
        if not conv:
            return self.error(400, "conversation مطلوب.")
        with JOBS_LOCK:
            found = [j for j in JOBS.values()
                     if j.user == u["id"] and j.conversation == conv and not j.cancelled and j.created >= since - 5]
        if not found:
            return self.reply(200, {"job": None})
        job = max(found, key=lambda j: j.created)
        return self.reply(200, {"job": job.state()})

    def job_api(self, u, method, path):
        parts = path[len("/gateway/jobs/"):].split("/")
        with JOBS_LOCK:
            job = JOBS.get(parts[0])
        if not job or job.user != u["id"]:
            return self.error(404, "الرد هذا مو موجود (يمكن البوابة أعادت التشغيل).")
        if method == "DELETE":
            job.cancel()
            return self.reply(200, {"cancelled": True})
        if method == "GET" and len(parts) == 1 and job.temporary and job.done:
            state = job.state()
            job.forget()
            return self.reply(200, state)
        if len(parts) > 1 and parts[1] == "notify" and method == "POST":
            # التطبيق راح للخلفية: أول ما يخلص الرد ارسل تنبيه
            job.notify = True
            if job.done:
                job.after_done()
            return self.reply(200, {"done": job.done})
        return self.reply(200, job.state())

    # ── ملخص الصباح ──
    def brief_api(self, u, method):
        if not has(u, "servers"):
            return self.error(403, "ما عندك صلاحية السيرفرات.")
        if method == "POST":
            if u["role"] != "owner":
                return self.error(403, "للمالك بس.")
            req = json.loads(self.body() or b"{}")
            with LOCK:
                cfg = load(CONFIG, {})
                b = cfg.setdefault("brief", {"enabled": True, "time": "07:00"})
                if "enabled" in req:
                    b["enabled"] = bool(req["enabled"])
                if re.fullmatch(r"\d{1,2}:\d{2}", str(req.get("time", ""))):
                    h, m = map(int, req["time"].split(":"))
                    b["time"] = "%02d:%02d" % (h % 24, m % 60)
                save(CONFIG, cfg)
        if "now" in urllib.parse.urlsplit(self.path).query:
            return self.reply(200, dict(build_brief(), settings=brief_settings()))
        latest = load(BRIEF, {})
        return self.reply(200, dict(latest, settings=brief_settings()))

    def set_name(self, u):
        name = str(json.loads(self.body() or b"{}").get("name", "")).strip()[:30]
        with LOCK:
            data = load(USERS, {"users": []})
            for x in data["users"]:
                if x["id"] == u["id"]:
                    if name:
                        x["display_name"] = name
                    else:
                        x.pop("display_name", None)
            save(USERS, data)
        return self.reply(200, {"name": name})

    def register_push(self, u):
        req = json.loads(self.body() or b"{}")
        if req.get("platform") == "unifiedpush":
            # الأندرويد: عنوان ntfy (UnifiedPush) نرسل له الإشعار
            endpoint = str(req.get("endpoint", "")).strip()
            device = str(req.get("device_id", ""))[:64]
            if not re.match(r"^https?://[^\s]{8,400}$", endpoint):
                return self.error(400, "عنوان الإشعارات غلط.")
            with LOCK:
                data = load(USERS, {"users": []})
                for x in data["users"]:
                    if x["id"] == u["id"]:
                        ups = [e for e in x.get("up", []) if e["endpoint"] != endpoint and (not device or e.get("device") != device)]
                        if not req.get("remove"):
                            ups.append({"endpoint": endpoint, "device": device, "at": int(time.time())})
                        x["up"] = ups[-5:]
                save(USERS, data)
            return self.reply(200, {"push": True})
        token = re.sub(r"[^0-9a-fA-F]", "", str(req.get("token", "")))
        env = "sandbox" if req.get("env") == "sandbox" else "production"
        if not 32 <= len(token) <= 200:
            return self.error(400, "رمز التنبيهات غلط.")
        if req.get("platform") in ("live_start", "live"):
            # الآيفون: رموز الحالة الحية (تبدأ من البوابة، أو تحدّث وحدة شغّالة)
            lid = str(req.get("id", ""))[:60]
            def put(x):
                if req["platform"] == "live_start":
                    x["live_start"] = ([t for t in x.get("live_start", []) if t["token"] != token]
                                       + [{"token": token, "env": env}])[-5:]
                elif lid:
                    x.setdefault("live_tokens", {})[lid] = {"token": token, "env": env}
            update_user(u["id"], put)
            return self.reply(200, {"push": True})
        with LOCK:
            data = load(USERS, {"users": []})
            for x in data["users"]:
                if x["id"] == u["id"]:
                    tokens = [t for t in x.get("push", []) if t["token"] != token]
                    x["push"] = (tokens + [{"token": token, "env": env}])[-5:]
            save(USERS, data)
        return self.reply(200, {"push": bool(load(CONFIG, {}).get("apns"))})

    # ── تمرير الطلب (مع البث كلمة كلمة) ──
    def fetch(self, upstream, rest):
        target = urllib.parse.urlsplit(upstream)
        conn = http.client.HTTPConnection(target.hostname, target.port or 80, timeout=15)
        conn.request("GET", target.path.rstrip("/") + rest)
        r = conn.getresponse()
        return r.status, r.read()

    def proxy(self, method, upstream, rest, data, extra_headers=None, on_status=None):
        target = urllib.parse.urlsplit(upstream)
        query = urllib.parse.urlsplit(self.path).query
        path = target.path.rstrip("/") + rest + ("?" + query if query else "")
        if target.scheme == "https":
            conn = http.client.HTTPSConnection(target.hostname, target.port or 443, timeout=600)
        else:
            conn = http.client.HTTPConnection(target.hostname, target.port or 80, timeout=600)
        headers = {"Content-Type": self.headers.get("Content-Type", "application/json"), "Accept": "*/*"}
        headers.update(extra_headers or {})
        try:
            conn.request(method, path, body=data, headers=headers)
            r = conn.getresponse()
        except OSError:
            return self.error(502, "البوابة ما قدرت توصل للخدمة (%s). تأكد إنها شغالة." % target.netloc)
        if on_status:
            on_status(r.status)

        self.send_response(r.status)
        self.send_header("Content-Type", r.getheader("Content-Type", "application/json"))
        if getattr(self, "skill_used", None):
            self.send_header("X-Skill", urllib.parse.quote(self.skill_used))
        if method == "HEAD":
            self.send_header("Content-Length", "0")
            self.end_headers()
            conn.close()
            return
        self.send_header("Transfer-Encoding", "chunked")
        self.end_headers()
        while True:
            chunk = r.read1(65536) if hasattr(r, "read1") else r.read(4096)
            if not chunk:
                break
            self.wfile.write(b"%x\r\n%s\r\n" % (len(chunk), chunk))
            self.wfile.flush()
        self.wfile.write(b"0\r\n\r\n")
        self.wfile.flush()
        conn.close()

    # ── API البوابة ──
    def pair(self):
        req = json.loads(self.body() or b"{}")
        raw = str(req.get("code", ""))
        # أرقام عربية (٠١٢) أو مسافات: نحولها لأرقام إنجليزية
        code = "".join(str(int(ch)) for ch in raw if ch.isdigit())
        result, err = redeem(code, str(req.get("device", ""))[:40], self.client_ip(),
                             str(req.get("device_id", ""))[:64])
        if err:
            sys.stderr.write("pair failed\n")
            return self.error(403, err)
        user = next(x for x in load(USERS, {"users": []})["users"] if x["id"] == result["user"]["id"])
        result["services"] = services(user)
        result["gid"] = gateway_id()
        self.reply(200, result)

    # ── التحديث بضغطة: ننزّل النسخة الجديدة، نتأكد إنها سليمة، ونعيد التشغيل ──
    def update(self, u, method):
        if u["role"] != "owner":
            return self.error(403, "للمالك بس.")
        url = load(CONFIG, {}).get("update_url", DEFAULT_UPDATE_URL)
        try:
            with urllib.request.urlopen(url, timeout=20) as r:
                code = r.read()
        except Exception:
            # بايثون الماك أحياناً ما يلقى شهادات SSL: نجرب curl
            try:
                code = subprocess.run(["curl", "-fsSL", "--max-time", "30", url], capture_output=True, check=True).stdout
            except Exception as e:
                return self.error(502, "ما قدرت أنزّل التحديث: %s" % e)
        m = re.search(rb'^VERSION = "([0-9.]+)"', code, re.M)
        if not m or b"class Gateway" not in code:
            return self.error(502, "الملف اللي نزل مو بوابة مساعدي.")
        latest = m.group(1).decode()
        newer = tuple(map(int, latest.split("."))) > tuple(map(int, VERSION.split(".")))
        if method == "GET" or not newer:
            return self.reply(200, {"version": VERSION, "latest": latest, "available": newer})
        try:
            compile(code, "gateway.py", "exec")
        except SyntaxError as e:
            return self.error(502, "التحديث فيه خطأ، ما ركّبته: %s" % e)
        me = os.path.abspath(__file__)
        shutil.copy2(me, me + ".bak")
        tmp = me + ".new"
        with open(tmp, "wb") as f:
            f.write(code)
        os.replace(tmp, me)
        self.reply(200, {"version": VERSION, "latest": latest, "updated": True})
        # launchd (KeepAlive) يشغّلها من جديد بالنسخة الجديدة
        threading.Timer(1.0, lambda: os._exit(0)).start()

    def me(self, u):
        self.reply(200, {"gid": gateway_id(), "user": public(u), "services": services(u), "settings": shared_settings(u), "memory": u.get("memory", ""), "memory_items": public_items(mem_items(u)),
            "memory_proposal": u.get("mem_proposal"), "learned": u.get("learned"), "claude": {
            "shared": bool(shared_claude_key()), "own_key": bool(u.get("claude_key")),
            "limit": None if u["role"] == "owner" or u.get("claude_key") else u.get("claude_limit", CLAUDE_DEFAULT_LIMIT),
            "used": claude_used(u),
        }})

    # ── إعدادات مشتركة: الجهاز الجديد ياخذها تلقائياً بعد الربط ──
    def settings(self, u, method):
        if method == "POST":
            if u["role"] != "owner":
                return self.error(403, "للمالك بس.")
            req = json.loads(self.body() or b"{}")
            with LOCK:
                cfg = load(CONFIG, {})
                shared = cfg.setdefault("shared", {})
                for k in ("kuma_slug", "wake_url"):
                    if k in req:
                        v = str(req[k] or "").strip()
                        if v:
                            shared[k] = v
                        else:
                            shared.pop(k, None)
                if "track17_key" in req:
                    # مفتاح 17TRACK لتتبع الشحنات: على الماك بس
                    v = re.sub(r"[^A-Za-z0-9_\-]", "", str(req["track17_key"] or ""))[:80]
                    if v:
                        cfg["track17_key"] = v
                    else:
                        cfg.pop("track17_key", None)
                if "google_maps_key" in req:
                    # مفتاح Google Maps لوقت الطلعة مع الزحمة: على الماك بس
                    v = re.sub(r"[^A-Za-z0-9_\-]", "", str(req["google_maps_key"] or ""))[:80]
                    if v:
                        cfg["google_maps_key"] = v
                    else:
                        cfg.pop("google_maps_key", None)
                if "aeroapi_key" in req:
                    # مفتاح FlightAware لمتابعة الرحلات: يتخزّن على الماك وما يرجع لأي جهاز
                    v = re.sub(r"[^A-Za-z0-9]", "", str(req["aeroapi_key"] or ""))[:80]
                    if v:
                        cfg["aeroapi_key"] = v
                    else:
                        cfg.pop("aeroapi_key", None)
                save(CONFIG, cfg)
        return self.reply(200, shared_settings(u))

    # ── ذاكرتك: معلومات عنك تنضاف لكل محادثة، ومشتركة بين أجهزتك ──
    def memory(self, u, method):
        if method == "POST":
            req = json.loads(self.body() or b"{}")

            def put(x):
                cur = mem_items(x)
                if isinstance(req.get("items"), list):
                    by_id = {i["id"]: i for i in cur}
                    new = []
                    for i in req["items"]:
                        old = by_id.get(i.get("id")) or {}
                        new.append(dict(old, text=i.get("text", old.get("text")), cat=i.get("cat", old.get("cat")),
                                        id=old.get("id") or i.get("id")))
                else:
                    # تطبيق قديم يرسل نص: نحافظ على تفاصيل الأسطر اللي ما تغيّرت
                    by_text = {i["text"]: i for i in cur}
                    new = [by_text.get(_norm(l)) or {"text": l, "cat": "other", "at": int(time.time())}
                           for l in str(req.get("memory", ""))[:MAX_MEMORY].splitlines() if _norm(l)]
                return set_mem(x, new)
            items = update_user(u["id"], put) or []
            EMBED_EVENT.set()
            return self.reply(200, {"memory": "\n".join(i["text"] for i in items), "items": public_items(items)})
        items = mem_items(u)
        return self.reply(200, {"memory": "\n".join(i["text"] for i in items), "items": public_items(items),
                                "proposal": u.get("mem_proposal")})

    # ── «تذكّر …» / «انسَ …» من المحادثة: تنفّذ على طول، ومعها تراجع ──
    def memory_command(self, u):
        req = json.loads(self.body() or b"{}")
        text = str(req.get("text", "")).strip()[:1500]
        model = pick_local_model(str(req.get("model") or ""))
        if not text or not model:
            return self.error(400, "يحتاج موديل محلي.")
        before = mem_items(u)
        try:
            out = ask_json(model, COMMAND_PROMPT.replace("{memory}", _mem_list(before)).replace("{text}", text), timeout=180)
        except Exception as e:
            return self.error(502, "ما قدرت أعدّل الذاكرة: %s" % e)
        conv, title = str(req.get("conversation", ""))[:64], urllib.parse.unquote(str(req.get("title", "")))[:80]
        res = {}

        def do(x):
            items = mem_items(x)
            res["snapshot"] = [dict(i) for i in items]
            res["changes"] = apply_changes(items, out, conv, title)
            res["items"] = set_mem(x, items)
        update_user(u["id"], do)
        token = ""
        if res.get("changes"):
            token = secrets.token_hex(8)
            now = time.time()
            for k in [k for k, v in UNDO.items() if v[2] < now]:
                UNDO.pop(k, None)
            UNDO[token] = (u["id"], res["snapshot"], now + 3600)
            EMBED_EVENT.set()
        items = res.get("items", [])
        return self.reply(200, {"changes": res.get("changes", []), "undo": token,
                                "reply": _norm(out.get("reply", ""))[:200],
                                "memory": "\n".join(i["text"] for i in items), "items": public_items(items)})

    def memory_undo(self, u):
        token = str(json.loads(self.body() or b"{}").get("undo", ""))
        entry = UNDO.pop(token, None)
        if not entry or entry[0] != u["id"]:
            return self.error(404, "ما عاد أقدر أتراجع عنها.")
        items = update_user(u["id"], lambda x: set_mem(x, entry[1])) or []
        return self.reply(200, {"memory": "\n".join(i["text"] for i in items), "items": public_items(items)})

    def memory_proposal(self, u):
        accept = bool(json.loads(self.body() or b"{}").get("accept"))
        res = {}

        def do(x):
            res["changes"] = apply_proposal(x, accept)
            res["items"] = mem_items(x)
        update_user(u["id"], do)
        items = res.get("items", [])
        return self.reply(200, {"applied": accept, "memory": "\n".join(i["text"] for i in items),
                                "items": public_items(items)})

    # ── يتعلّم من المحادثة: الموديل المحلي يطلّع معلومات ثابتة عنك (على الماك بس) ──
    def learn(self, u):
        """ما يشغّل الموديل الحين: يحطها في طابور، وتنعمل لما Ollama يفضى (ما تبطّئ أسئلتك)."""
        req = json.loads(self.body() or b"{}")
        model = str(req.get("model") or "")
        if not model or model.startswith("claude"):
            return self.error(400, "يحتاج موديل محلي.")
        lines = []
        skip_reply = False
        for m in (req.get("messages") or [])[-24:]:
            text = str(m.get("content") or "").strip()
            user = m.get("role") == "user"
            if user and text.startswith("[[data:"):
                skip_reply = True          # تقرير (حالة الماك/الـ NAS…): لا هو ولا رده
                continue
            if not user and skip_reply:
                skip_reply = False
                continue
            skip_reply = False
            if text:
                # رد المساعد للسياق بس، فيكفي أوله
                lines.append("المستخدم: " + text[:2500] if user else "المساعد: " + text[:400])
        if any(l.startswith("المستخدم") for l in lines):
            with BUSY_LOCK:
                # محادثة وحدة لكل شخص بالطابور (الأحدث تكفي)
                LEARN_QUEUE[:] = [j for j in LEARN_QUEUE if j["user"] != u["id"]]
                LEARN_QUEUE.append({"user": u["id"], "model": model, "convo": "\n\n".join(lines)[-14000:],
                                    "conversation": str(req.get("conversation", ""))[:64],
                                    "title": str(req.get("title", ""))[:80]})
            LEARN_EVENT.set()
        return self.reply(200, {"queued": True})

    # ── نسخة احتياطية للمحادثات: كل شخص له ملف واحد على الماك ──
    def backup(self, u, method):
        path = os.path.join(BACKUPS, re.sub(r"[^0-9a-f]", "", u["id"]) + ".json")
        if method == "POST":
            n = int(self.headers.get("Content-Length") or 0)
            if n <= 0 or n > MAX_BACKUP:
                return self.error(413, "النسخة كبيرة زيادة.")
            data = self.rfile.read(n)
            try:
                new = json.loads(data)
            except ValueError:
                return self.error(400, "ملف غير صالح.")
            # المحذوفات ما تضيع: نجمعها مع اللي في النسخة القديمة (لو جهاز بتطبيق قديم رفع بدونها)
            try:
                old = json.load(open(path)) if os.path.exists(path) else {}
            except ValueError:
                old = {}
            for field in ("deleted", "deletedMessages"):
                merged = dict(old.get(field) or {})
                for k, v in (new.get(field) or {}).items():
                    merged[k] = max(int(v), int(merged.get(k, 0)))
                if merged:
                    new[field] = merged
            deleted = new.get("deleted") or {}
            if new.get("deleted") or new.get("deletedMessages"):
                new["conversations"] = [c for c in new.get("conversations", [])
                                        if str(min((m.get("createdAt", 0) for m in c.get("messages", [])), default=0)) not in deleted]
                data = json.dumps(new, ensure_ascii=False).encode()
            os.makedirs(BACKUPS, exist_ok=True)
            tmp = path + ".tmp"
            with open(tmp, "wb") as f:
                f.write(data)
            os.replace(tmp, path)
            # تغيّر شي فعلاً؟ نقول لأجهزتك الثانية تزامن الحين (مو الجهاز اللي رفع)
            if _backup_print(new) != _backup_print(old):
                dev = re.sub(r"[^0-9a-f]", "", (urllib.parse.parse_qs(urllib.parse.urlsplit(self.path).query).get("device") or [""])[0])[:32]
                threading.Thread(target=send_sync, args=(u["id"], dev), daemon=True).start()
            return self.reply(200, {"size": n, "at": int(os.path.getmtime(path))})
        if method == "DELETE":
            if os.path.exists(path):
                os.remove(path)
            return self.reply(200, {"deleted": True})
        if not os.path.exists(path):
            return self.error(404, "ما فيه نسخة محفوظة على الماك.")
        if "info" in urllib.parse.urlsplit(self.path).query:
            return self.reply(200, {"size": os.path.getsize(path), "at": int(os.path.getmtime(path))})
        with open(path, "rb") as f:
            data = f.read()
        self.send_response(200)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    # ── صور المحادثات: كل صورة ترتفع مرة وحدة (اسمها = بصمتها sha256) ──
    def image(self, u, method, digest):
        if not re.fullmatch(r"[0-9a-f]{64}", digest):
            return self.error(400, "اسم صورة غلط.")
        folder = os.path.join(IMAGES, re.sub(r"[^0-9a-f]", "", u["id"]))
        path = os.path.join(folder, digest)
        if method == "PUT":
            n = int(self.headers.get("Content-Length") or 0)
            if n <= 0 or n > MAX_IMAGE:
                return self.error(413, "الصورة كبيرة زيادة.")
            data = self.rfile.read(n)
            if hashlib.sha256(data).hexdigest() != digest:
                return self.error(400, "الصورة وصلت ناقصة.")
            os.makedirs(folder, exist_ok=True)
            with open(path + ".tmp", "wb") as f:
                f.write(data)
            os.replace(path + ".tmp", path)
            return self.reply(200, {"ok": True})
        if not os.path.exists(path):
            return self.error(404, "الصورة مو موجودة.")
        if method == "HEAD":
            self.send_response(200)
            self.send_header("Content-Length", "0")
            self.end_headers()
            return
        with open(path, "rb") as f:
            data = f.read()
        self.send_response(200)
        self.send_header("Content-Type", "application/octet-stream")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    # ── Claude: مفتاح المالك مع حد يومي، أو مفتاح الشخص نفسه بدون حد ──
    def claude_shared(self, u, method):
        if u["role"] != "owner":
            return self.error(403, "للمالك بس.")
        if method == "POST":
            key = str(json.loads(self.body() or b"{}").get("key", "")).strip()
            with LOCK:
                cfg = load(CONFIG, {})
                if key:
                    cfg["claude_key"] = key
                else:
                    cfg.pop("claude_key", None)
                save(CONFIG, cfg)
        return self.reply(200, {"shared": bool(shared_claude_key())})

    def claude_own(self, u, method):
        if not has(u, "claude"):
            return self.error(403, "Claude مو مسموح لك.")
        if method == "POST":
            key = str(json.loads(self.body() or b"{}").get("key", "")).strip()
            with LOCK:
                data = load(USERS, {"users": []})
                for x in data["users"]:
                    if x["id"] == u["id"]:
                        if key:
                            x["claude_key"] = key
                        else:
                            x.pop("claude_key", None)
                save(USERS, data)
        return self.me(find_user_by_id(u["id"]))

    def claude(self, u, method, rest):
        self.skill_used = None
        if not has(u, "claude"):
            return self.error(403, "Claude مو مسموح لك.")
        if (method, rest) not in (("POST", "/v1/messages"), ("GET", "/v1/models")):
            return self.error(403, "هذي العملية مو مسموحة.")
        own = u.get("claude_key")
        key = own or shared_claude_key()
        if not key:
            return self.error(503, "Claude مو مفعّل في البوابة. المالك يضيف مفتاحه من الإعدادات ← العائلة.")
        limited = not own and u["role"] != "owner"
        limit = u.get("claude_limit", CLAUDE_DEFAULT_LIMIT)
        counting = method == "POST"
        if counting and limited and claude_used(u) >= limit:
            return self.error(429, "خلصت رسائل Claude اليوم (%d). ترجع بكرة، أو حط مفتاحك الخاص من الإعدادات." % limit)

        data = self.body() if method == "POST" else None
        if data and not has(u, "images") and b'"type":"image"' in data.replace(b" ", b""):
            return self.error(403, "إرسال الصور مو مسموح لك.")
        if data and self.headers.get("X-Skills") != "off":
            try:
                req = json.loads(data)
                sk = skill_apply(u, req)
                if sk:
                    self.skill_used = sk["name"]
                    data = json.dumps(req).encode()
            except Exception as e:
                sys.stderr.write("skills: %s\n" % e)

        def counted(status):
            if counting and status == 200:
                with LOCK:
                    users = load(USERS, {"users": []})
                    for x in users["users"]:
                        if x["id"] == u["id"]:
                            x["claude_usage"] = {"day": today(), "count": claude_used(x) + 1}
                    save(USERS, users)

        headers = {"x-api-key": key, "anthropic-version": self.headers.get("anthropic-version", "2023-06-01")}
        return self.proxy(method, load(CONFIG, {}).get("claude_api", CLAUDE_API), rest, data, headers, counted)

    def users(self, u, method, path):
        if u["role"] != "owner":
            return self.error(403, "إدارة العائلة للمالك بس.")
        user_id = path[len("/gateway/users"):].strip("/")
        with LOCK:
            data = load(USERS, {"users": []})
            if method == "GET" and not user_id:
                return self.reply(200, {"users": [public(x) for x in data["users"]]})

            if method == "POST" and not user_id:
                req = json.loads(self.body() or b"{}")
                user = {
                    "id": secrets.token_hex(4), "name": req.get("name", "شخص")[:40], "role": "member",
                    "token_hash": token_hash(new_token()),  # يتغيّر لما يمسح رمز الدعوة
                    "perms": {p: bool(req.get("perms", {}).get(p)) for p in PERMS},
                    "models": req.get("models", ["*"]), "disabled": False, "created": now(), "last_used": 0,
                    "paired": False, "claude_limit": int(req.get("claude_limit", CLAUDE_DEFAULT_LIMIT)),
                }
                data["users"].append(user)
                save(USERS, data)
                code = create_pair_code("member", user["id"])
                user["invite_expires"] = now() + 600
                return self.reply(200, {"user": public(user), "code": code, "expires_in": 600})

            user = next((x for x in data["users"] if x["id"] == user_id), None)
            if not user:
                return self.error(404, "ما لقيت هذا الشخص.")

            if method == "PATCH":
                req = json.loads(self.body() or b"{}")
                for key in ("name", "models", "disabled"):
                    if key in req and user["role"] != "owner":
                        user[key] = req[key]
                if "claude_limit" in req:
                    user["claude_limit"] = max(0, min(500, int(req["claude_limit"])))
                if "perms" in req and user["role"] != "owner":
                    user["perms"] = {p: bool(req["perms"].get(p)) for p in PERMS}
                save(USERS, data)
                return self.reply(200, {"user": public(user)})

            if method == "POST" and path.endswith("/code"):
                return self.reply(200, {"code": create_pair_code(user["role"], user["id"]), "expires_in": 600})

            if method == "DELETE":
                if user["role"] == "owner" and sum(1 for x in data["users"] if x["role"] == "owner") == 1:
                    return self.error(400, "ما تقدر تحذف آخر مالك.")
                data["users"] = [x for x in data["users"] if x["id"] != user_id]
                save(USERS, data)
                return self.reply(200, {"ok": True})
        self.error(405, "طلب غير مدعوم.")


# ─────────── قفل Ollama ───────────

ENV_PLIST = os.path.expanduser("~/Library/LaunchAgents/com.user.ollama-env.plist")


def ollama_locked():
    """مقفول = Ollama يسمع على الماك نفسه بس (127.0.0.1)."""
    try:
        out = subprocess.run(["launchctl", "getenv", "OLLAMA_HOST"], capture_output=True, text=True, timeout=5).stdout
        return out.strip().startswith("127.0.0.1")
    except Exception:
        return False


def set_ollama_lock(locked):
    """يغيّر OLLAMA_HOST ويعيد تشغيل Ollama. يرجّع رسالة خطأ أو None."""
    to = "127.0.0.1:11434" if locked else "0.0.0.0:11434"
    frm = "0.0.0.0:11434" if locked else "127.0.0.1:11434"
    try:
        # نثبّت الإعداد بعد إعادة تشغيل الماك
        if os.path.exists(ENV_PLIST):
            with open(ENV_PLIST, encoding="utf-8") as f:
                text = f.read()
            with open(ENV_PLIST, "w", encoding="utf-8") as f:
                f.write(text.replace("OLLAMA_HOST " + frm, "OLLAMA_HOST " + to))
        subprocess.run(["launchctl", "setenv", "OLLAMA_HOST", to], check=True, timeout=5)
        subprocess.run(["osascript", "-e", 'quit app "Ollama"'], timeout=10)
        time.sleep(2)
        subprocess.run(["open", "-a", "Ollama"], timeout=10)
    except Exception as e:
        return "ما قدرت أغيّر إعداد Ollama: %s" % e
    # ننتظر Ollama يرجع (لين 20 ثانية)
    for _ in range(20):
        time.sleep(1)
        try:
            conn = http.client.HTTPConnection("127.0.0.1", 11434, timeout=2)
            conn.request("GET", "/")
            if conn.getresponse().status == 200:
                return None
        except OSError:
            pass
    return "Ollama ما رجع يشتغل. افتحه يدوي على الماك."


CLAUDE_API = "https://api.anthropic.com"


def shared_claude_key():
    return load(CONFIG, {}).get("claude_key", "")


LEARN_PROMPT = """مهمتك تطلّع من المحادثة معلومات ثابتة عن المستخدم نفسه، تفيد مساعده في محادثات جاية.

احفظ بس:
- اسمه، شغله، مدينته، لغته أو لهجته
- أجهزته وأنظمته وسيرفراته ومشاريعه المستمرة
- طريقته المفضّلة في الردود (مختصر، بالعامية، بالتفصيل…)
- اهتمامات ثابتة ذكرها هو بنفسه

لا تحفظ:
- أشياء مؤقتة (اليوم، بكرة، موعد، مزاج، مشكلة انحلّت)
- معلومات عن ناس ثانيين، أو أسئلة عامة ما تخصّه
- أي شي قاله المساعد وما أكّده المستخدم
- كلمات سر، مفاتيح، أرقام حسابات أو هويات
- صحة أو أمراض أو أمور حساسة

اللي محفوظ من قبل (لا تكرره):
{memory}

المحادثة:
{convo}

رد بـ JSON بس بهالشكل: {"facts": ["جملة قصيرة", ...]}
كل جملة بالعربي، قصيرة، بصيغة الغائب (مثل: يشتغل مطوّر تطبيقات). لو ما فيه شي جديد يستاهل: {"facts": []}"""


# ── الردود بالخلفية ──
JOBS = {}
JOBS_LOCK = threading.Lock()
JOB_TTL = 6 * 3600
JOB_TTL_TEMP = 15 * 60   # المؤقتة: لو ما رجع لها أحد، تنمسح بعد ربع ساعة


class Job:
    """رد واحد: يقرا من Ollama ويحفظ كل سطر، وأي اتصال (أو إعادة اتصال) يقرا منه."""

    def __init__(self, user, title, conversation):
        self.id = secrets.token_hex(8)
        self.user = user
        self.title = title
        self.conversation = conversation
        self.created = time.time()
        self.cond = threading.Condition()
        self.lines = []
        self.status = None
        self.done = False
        self.error = None
        self.content = []
        self.thinking = []
        self.final = {}
        self.notify = False
        self.detached = False
        self.cancelled = False
        self.pushed = False
        self.temporary = False   # محادثة مؤقتة: ما نخلي منها نسخة بعد ما توصل
        self.question = ""
        self.conn = None

    def run(self, upstream, data):
        with BUSY_LOCK:
            BUSY["active"] += 1
        try:
            target = urllib.parse.urlsplit(upstream)
            self.conn = http.client.HTTPConnection(target.hostname, target.port or 80, timeout=600)
            self.conn.request("POST", target.path.rstrip("/") + "/api/chat", body=data,
                              headers={"Content-Type": "application/json"})
            r = self.conn.getresponse()
            with self.cond:
                self.status = r.status
                self.cond.notify_all()
            buf = b""
            while not self.cancelled:
                chunk = r.read1(65536)
                if not chunk:
                    break
                buf += chunk
                while b"\n" in buf:
                    line, buf = buf.split(b"\n", 1)
                    if line.strip():
                        self.add(line + b"\n")
            if buf.strip():
                self.add(buf.strip() + b"\n")
        except Exception as e:
            if not self.cancelled:
                self.error = "البوابة ما قدرت تكمّل مع Ollama: %s" % e
                with self.cond:
                    if self.status is None:
                        self.status = 502
                self.add(json.dumps({"error": self.error}, ensure_ascii=False).encode() + b"\n")
        finally:
            with BUSY_LOCK:
                BUSY["active"] -= 1
                BUSY["last"] = time.time()
            try:
                self.conn and self.conn.close()
            except Exception:
                pass
            with self.cond:
                self.done = True
                self.cond.notify_all()
            self.after_done()
            # للتذكّر لاحقاً (المؤقتة ما تنحفظ أبداً)
            if not self.temporary and not self.cancelled and not self.error and self.conversation:
                try:
                    archive_add(self.user, self.conversation, self.title, self.question, "".join(self.content))
                except Exception as e:
                    sys.stderr.write("archive failed: %s\n" % e)

    def add(self, line):
        try:
            d = json.loads(line)
        except ValueError:
            d = {}
        msg = d.get("message") or {}
        with self.cond:
            if msg.get("content"):
                self.content.append(msg["content"])
            if msg.get("thinking"):
                self.thinking.append(msg["thinking"])
            if d.get("error"):
                self.error = d["error"]
            if d.get("done"):
                self.final = {k: d.get(k) for k in ("done_reason", "eval_count", "eval_duration", "total_duration")}
            self.lines.append(line)
            self.cond.notify_all()

    def cancel(self):
        self.cancelled = True
        try:
            self.conn and self.conn.sock and self.conn.sock.shutdown(2)   # Ollama يوقف الكتابة
        except Exception:
            pass

    def state(self):
        with self.cond:
            return dict(self.final, id=self.id, done=self.done, error=self.error,
                        content="".join(self.content), thinking="".join(self.thinking))

    def forget(self):
        """يمسح محتوى الرد من البوابة (للمحادثة المؤقتة)."""
        with self.cond:
            self.lines, self.content, self.thinking = [], [], []
        with JOBS_LOCK:
            JOBS.pop(self.id, None)

    def after_done(self):
        """لو أحد طلب تنبيه (أو الجوال انقطع): نرسله مرة وحدة."""
        if self.pushed or self.cancelled or not (self.notify or self.detached):
            return
        self.pushed = True
        text = re.sub(r"[#*`>_\[\]]", "", "".join(self.content)).strip()
        if self.temporary:
            # المحادثة المؤقتة: التنبيه ما يبين شي من الرد (ولا العنوان)
            self.title = "مساعدي"
            body = "الرد جاهز في المحادثة المؤقتة"
        elif self.error and not text:
            body = "ما اكتمل الرد. افتح المحادثة وجرّب مرة ثانية."
        else:
            body = re.sub(r"\s+", " ", text)[:180] or "الرد جاهز"
        threading.Thread(target=send_push, args=(self.user, self.title or "الرد جاهز", body,
                                                  {"conversation": self.conversation, "job": self.id}),
                         daemon=True).start()


# ── البحث في الدراسات (بدون مفاتيح: OpenAlex + PubMed) ──
STUDIES_UA = "Mosaadi/1.0 (private self-hosted assistant)"


def _get_json(url, timeout=15):
    r = urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": STUDIES_UA}), timeout=timeout)
    return json.loads(r.read().decode("utf-8", "replace"))


def _openalex(q, n):
    url = "https://api.openalex.org/works?" + urllib.parse.urlencode({
        "search": q, "per-page": n, "filter": "has_abstract:true,type:article|review",
        "select": "title,publication_year,primary_location,abstract_inverted_index,doi,id,cited_by_count,type,authorships",
    })
    out = []
    for w in _get_json(url).get("results", []):
        inv = w.get("abstract_inverted_index") or {}
        words = sorted((pos, word) for word, positions in inv.items() for pos in positions)
        abstract = " ".join(word for _, word in words)
        loc = (w.get("primary_location") or {})
        venue = ((loc.get("source") or {}).get("display_name")) or ""
        authors = [((a.get("author") or {}).get("display_name") or "") for a in (w.get("authorships") or [])[:3]]
        out.append({
            "title": (w.get("title") or "").strip(), "year": w.get("publication_year"), "venue": venue,
            "authors": [a for a in authors if a], "abstract": abstract[:2500],
            "url": w.get("doi") or loc.get("landing_page_url") or w.get("id") or "",
            "source": "OpenAlex", "cited": w.get("cited_by_count") or 0,
            "review": w.get("type") == "review",
        })
    return out


def _pubmed(q, n):
    base = "https://eutils.ncbi.nlm.nih.gov/entrez/eutils/"
    ids = _get_json(base + "esearch.fcgi?" + urllib.parse.urlencode(
        {"db": "pubmed", "term": q, "retmax": n, "retmode": "json", "sort": "relevance"})).get("esearchresult", {}).get("idlist", [])
    if not ids:
        return []
    xml = urllib.request.urlopen(urllib.request.Request(base + "efetch.fcgi?" + urllib.parse.urlencode(
        {"db": "pubmed", "id": ",".join(ids), "retmode": "xml"}), headers={"User-Agent": STUDIES_UA}), timeout=15).read().decode("utf-8", "replace")
    out = []
    for art in re.findall(r"(?s)<PubmedArticle>(.*?)</PubmedArticle>", xml):
        pmid = (re.search(r"<PMID[^>]*>(\d+)</PMID>", art) or [None, ""])[1]
        title = _xml_text((re.search(r"(?s)<ArticleTitle>(.*?)</ArticleTitle>", art) or [None, ""])[1])
        abstract = " ".join(_xml_text(a) for a in re.findall(r"(?s)<AbstractText[^>]*>(.*?)</AbstractText>", art))
        year = (re.search(r"(?s)<PubDate>.*?<Year>(\d{4})</Year>", art) or [None, None])[1]
        venue = _xml_text((re.search(r"(?s)<Journal>.*?<Title>(.*?)</Title>", art) or [None, ""])[1])
        types = re.findall(r"<PublicationType[^>]*>(.*?)</PublicationType>", art)
        if not abstract:
            continue
        out.append({
            "title": title, "year": int(year) if year else None, "venue": venue, "authors": [],
            "abstract": abstract[:2500], "url": "https://pubmed.ncbi.nlm.nih.gov/%s/" % pmid, "source": "PubMed", "cited": 0,
            "review": any(t in ("Meta-Analysis", "Systematic Review", "Review") for t in types),
        })
    return out


def find_studies(q, n=8):
    results, errors = [], []

    def run(fn, k):
        try:
            results.extend(fn(q, k))
        except Exception as e:
            errors.append("%s: %s" % (fn.__name__, e))

    threads = [threading.Thread(target=run, args=(_openalex, n)), threading.Thread(target=run, args=(_pubmed, max(3, n // 2)))]
    for t in threads:
        t.start()
    for t in threads:
        t.join(25)
    seen, out = set(), []
    # المراجعات المنهجية أول، بعدين الأكثر استشهاد
    for r in sorted(results, key=lambda r: (not r["review"], -(r["cited"] or 0))):
        key = re.sub(r"\W+", "", (r["title"] or "").lower())[:80]
        if not key or key in seen:
            continue
        seen.add(key)
        out.append(r)
    if errors:
        print("studies: " + "; ".join(errors), flush=True)
    return out[:n]


# ── استخراج النص من الملفات (مكتبة Python العادية بس) ──
def _xml_text(xml, para_tags=("w:p", "a:p", "text:p", "text:h", "p", "div", "br", "li", "tr", "h1", "h2", "h3")):
    xml = re.sub(r"(?is)<(script|style)[^>]*>.*?</\1>", " ", xml)
    for t in para_tags:
        xml = re.sub(r"(?i)</%s>|<%s\s*/>" % (re.escape(t), re.escape(t)), "\n", xml)
    xml = re.sub(r"(?i)<w:tab\s*/>|<text:tab\s*/>", "\t", xml)
    xml = re.sub(r"(?i)<w:br\s*/>|<a:br\s*/>|<text:line-break\s*/>", "\n", xml)
    txt = htmllib.unescape(re.sub(r"<[^>]+>", "", xml))
    txt = re.sub(r"[ \t\u00a0]+", " ", txt)
    return re.sub(r"\n\s*\n\s*\n+", "\n\n", txt).strip()


def _num(name):
    m = re.search(r"(\d+)", name)
    return int(m.group(1)) if m else 0


def extract_text(name, data):
    """يرجّع (النص، عدد الصفحات/الشرائح/الأوراق)."""
    ext = name.rsplit(".", 1)[-1].lower() if "." in name else ""
    if ext in ("docx", "docm", "dotx", "xlsx", "xlsm", "pptx", "pptm", "epub", "odt", "ods", "odp"):
        z = zipfile.ZipFile(io.BytesIO(data))
        names = z.namelist()
        budget = [80 << 20]   # حد اللي نفكّه: ملف صغير ممكن ينفك لجيجات (zip bomb)

        def read(n):
            size = z.getinfo(n).file_size
            if size > (40 << 20) or size > budget[0]:
                raise ValueError("الملف كبير مرة بعد فك الضغط.")
            budget[0] -= size
            return z.read(n).decode("utf-8", "replace")
        if ext.startswith("doc"):
            parts = ["word/document.xml"] + sorted(n for n in names if re.match(r"word/(footnotes|endnotes)\.xml", n))
            return "\n\n".join(_xml_text(read(n)) for n in parts if n in names), 1
        if ext.startswith("ppt"):
            slides = sorted((n for n in names if re.match(r"ppt/slides/slide\d+\.xml$", n)), key=_num)
            out = []
            for i, n in enumerate(slides, 1):
                notes = "ppt/notesSlides/notesSlide%d.xml" % _num(n)
                body = _xml_text(read(n))
                if notes in names:
                    nt = _xml_text(read(notes))
                    if nt:
                        body += "\n(ملاحظات: %s)" % nt
                out.append("── شريحة %d ──\n%s" % (i, body))
            return "\n\n".join(out), len(slides)
        if ext.startswith("xls"):
            shared = []
            if "xl/sharedStrings.xml" in names:
                for si in re.findall(r"(?s)<si>(.*?)</si>", read("xl/sharedStrings.xml")):
                    shared.append(htmllib.unescape("".join(re.findall(r"(?s)<t[^>]*>(.*?)</t>", si))))
            wb = read("xl/workbook.xml") if "xl/workbook.xml" in names else ""
            titles = re.findall(r'<sheet [^>]*name="([^"]+)"', wb)
            sheets = sorted((n for n in names if re.match(r"xl/worksheets/sheet\d+\.xml$", n)), key=_num)
            out, total = [], 0
            for i, n in enumerate(sheets):
                rows = []
                for row in re.findall(r"(?s)<row[^>]*>(.*?)</row>", read(n)):
                    cells = []
                    for attrs, inner in re.findall(r"(?s)<c([^>]*)>(.*?)</c>", row):
                        v = re.search(r"(?s)<v>(.*?)</v>", inner)
                        isv = re.search(r"(?s)<is>.*?<t[^>]*>(.*?)</t>", inner)
                        if 't="s"' in attrs and v:
                            try:
                                cells.append(shared[int(v.group(1))])
                            except (ValueError, IndexError):
                                cells.append("")
                        elif isv:
                            cells.append(htmllib.unescape(isv.group(1)))
                        else:
                            cells.append(htmllib.unescape(v.group(1)) if v else "")
                    if any(c.strip() for c in cells):
                        rows.append(" | ".join(c.replace("\n", " ") for c in cells))
                    total += 1
                    if total > 5000:
                        break
                title = titles[i] if i < len(titles) else "ورقة %d" % (i + 1)
                out.append("── %s ──\n%s" % (title, "\n".join(rows)))
            return "\n\n".join(out), len(sheets)
        if ext == "epub":
            opf = next((n for n in names if n.endswith(".opf")), None)
            order = []
            if opf:
                o = read(opf)
                base = opf.rsplit("/", 1)[0] + "/" if "/" in opf else ""
                items = dict(re.findall(r'<item [^>]*id="([^"]+)"[^>]*href="([^"]+)"', o))
                items.update({k: v for v, k in re.findall(r'<item [^>]*href="([^"]+)"[^>]*id="([^"]+)"', o)})
                order = [base + urllib.parse.unquote(items[i]) for i in re.findall(r'<itemref [^>]*idref="([^"]+)"', o) if i in items]
            order = [n for n in order if n in names] or sorted(n for n in names if n.endswith((".xhtml", ".html", ".htm")))
            return "\n\n".join(_xml_text(read(n)) for n in order), len(order)
        # OpenDocument
        return _xml_text(read("content.xml")), 1
    text = data.decode("utf-8", "replace")
    if ext == "rtf":
        text = re.sub(r"\\'([0-9a-f]{2})", lambda m: bytes.fromhex(m.group(1)).decode("cp1256", "replace"), text)
        text = re.sub(r"\\u(-?\d+)\??", lambda m: chr(int(m.group(1)) % 65536), text)
        text = re.sub(r"\\par[d]?\b", "\n", text)
        text = re.sub(r"\\[a-zA-Z]+-?\d* ?|[{}]", "", text)
        return text.strip(), 1
    if ext in ("html", "htm", "xhtml", "xml", "svg"):
        return _xml_text(text), 1
    # نص عادي؟ (مو ملف ثنائي)
    if data[:4000].count(b"\x00") == 0:
        return text, 1
    raise ValueError("هالنوع ما أعرف أقراه (%s)" % (ext or "بدون امتداد"))


# ── تنزيلات الموديلات بالخلفية ──
PULLS = {}
PULLS_LOCK = threading.Lock()


def start_pull(upstream, model):
    """يبدأ تنزيل (أو يرجّع اللي شغّال لنفس الموديل). Ollama يكمّل من حيث وقف لو انقطع قبل."""
    with PULLS_LOCK:
        p = PULLS.get(model)
        if p and (not p["done"] or time.time() - p["at"] < 5):
            return p
        p = {"lines": [], "done": False, "at": time.time(), "cond": threading.Condition()}
        PULLS[model] = p

    def run():
        def add(line):
            with p["cond"]:
                p["lines"].append(line)
                del p["lines"][:-50]
                p["cond"].notify_all()
        for attempt in range(5):     # النت قطع؟ نعيد (Ollama يكمّل من نفس النقطة)
            try:
                r = urllib.request.urlopen(urllib.request.Request(
                    upstream.rstrip("/") + "/api/pull", data=json.dumps({"model": model, "stream": True}).encode(),
                    headers={"Content-Type": "application/json"}), timeout=120)
                ok = False
                for raw in r:
                    raw = raw.strip()
                    if not raw:
                        continue
                    add(raw)
                    try:
                        st = json.loads(raw)
                    except ValueError:
                        continue
                    if st.get("error"):
                        attempt = 99
                        break
                    if st.get("status") == "success":
                        ok = True
                if ok or attempt == 99:
                    break
            except Exception as e:
                if attempt == 4:
                    add(json.dumps({"error": "التنزيل وقف: %s" % e}).encode())
                time.sleep(3)
        with p["cond"]:
            p["done"] = True
            p["at"] = time.time()
            p["cond"].notify_all()

    threading.Thread(target=run, daemon=True).start()
    return p


# ── تنبيهات الآيفون (Apple Push) ──
_APNS_JWT = [None, 0]


def _b64url(b):
    return base64.urlsafe_b64encode(b).rstrip(b"=").decode()


def _der_to_raw(der):
    """توقيع openssl (DER) ← الصيغة اللي تبيها Apple (r||s، 64 بايت)."""
    i = 2 if der[1] < 0x80 else 2 + (der[1] & 0x7F)
    out = b""
    for _ in range(2):
        n = der[i + 1]
        v = der[i + 2:i + 2 + n].lstrip(b"\x00")
        out += v.rjust(32, b"\x00")
        i += 2 + n
    return out


def apns_jwt(apns):
    if _APNS_JWT[0] and time.time() - _APNS_JWT[1] < 2400:
        return _APNS_JWT[0]
    head = _b64url(json.dumps({"alg": "ES256", "kid": apns["key_id"]}).encode())
    claims = _b64url(json.dumps({"iss": apns["team_id"], "iat": int(time.time())}).encode())
    msg = (head + "." + claims).encode()
    der = subprocess.run(["openssl", "dgst", "-sha256", "-sign", os.path.join(HOME, "apns.p8")],
                         input=msg, capture_output=True, check=True).stdout
    token = msg.decode() + "." + _b64url(_der_to_raw(der))
    _APNS_JWT[:] = [token, time.time()]
    return token


def send_unifiedpush(u, title, body, extra=None):
    """الأندرويد: يرسل للـ ntfy (UnifiedPush)، والتطبيق يطلّع الإشعار باسمه."""
    sent, dead = 0, []
    payload = json.dumps(dict(extra or {}, title=title, body=body), ensure_ascii=False).encode()
    for e in u.get("up", []):
        try:
            req = urllib.request.Request(e["endpoint"], data=payload, method="POST",
                                         headers={"Content-Type": "application/json", "TTL": "86400", "Urgency": "high"})
            with urllib.request.urlopen(req, timeout=15):
                sent += 1
        except urllib.error.HTTPError as err:
            if err.code in (404, 410):
                dead.append(e["endpoint"])
            sys.stderr.write("unifiedpush failed %s\n" % err.code)
        except Exception as err:
            sys.stderr.write("unifiedpush failed: %s\n" % err)
    if dead:
        update_user(u["id"], lambda x: x.update(up=[e for e in x.get("up", []) if e["endpoint"] not in dead]))
    return sent


def _backup_print(b):
    """بصمة محتوى النسخة (بدون وقت التصدير ونوع الجهاز): نعرف فيها إذا تغيّر شي فعلاً."""
    convs = []
    for c in (b or {}).get("conversations") or []:
        ms = sorted((int(m.get("createdAt", 0)), len(m.get("content") or ""), len(m.get("thinking") or ""))
                    for m in c.get("messages") or [])
        convs.append((ms[0][0] if ms else 0, c.get("title", ""), tuple(ms)))
    convs.sort()
    return hashlib.sha1(json.dumps([convs, sorted((b or {}).get("deleted", {}) or {}),
                                    sorted((b or {}).get("deletedMessages", {}) or {})]).encode()).hexdigest()


_SYNC_SENT = {}


def send_sync(user_id, except_dev=""):
    """إشعار صامت لأجهزتك الثانية: «فيه جديد، زامن». الآيفون بالخلفية (أبل تقرر متى)، والأندرويد على طول."""
    now = time.time()
    if now - _SYNC_SENT.get((user_id, except_dev), 0) < 3:
        return
    _SYNC_SENT[(user_id, except_dev)] = now
    u = find_user_by_id(user_id)
    if not u:
        return
    for e in u.get("up", []):
        if except_dev and _dev_hash(e.get("endpoint")) == except_dev:
            continue
        try:
            req = urllib.request.Request(e["endpoint"], data=json.dumps({"type": "sync"}).encode(), method="POST",
                                         headers={"Content-Type": "application/json", "TTL": "3600", "Urgency": "normal"})
            urllib.request.urlopen(req, timeout=15).close()
        except Exception as err:
            sys.stderr.write("sync push (android): %s\n" % err)
    apns = load(CONFIG, {}).get("apns")
    if not apns:
        return
    payload = json.dumps({"aps": {"content-available": 1}, "sync": 1}).encode()
    for t in u.get("push", []):
        if except_dev and _dev_hash(t.get("token")) == except_dev:
            continue
        host = "api.sandbox.push.apple.com" if t.get("env") == "sandbox" else "api.push.apple.com"
        try:
            subprocess.run(["curl", "-sS", "--http2", "-m", "20", "-o", "/dev/null",
                            "-H", "authorization: bearer " + apns_jwt(apns),
                            "-H", "apns-topic: " + apns.get("topic", "com.imosaab.mosaadi"),
                            "-H", "apns-push-type: background", "-H", "apns-priority: 5",
                            "--data-binary", "@-", "https://%s/3/device/%s" % (host, t["token"])],
                           input=payload, capture_output=True, timeout=30)
        except Exception as err:
            sys.stderr.write("sync push (ios): %s\n" % err)


def _dev_hash(s):
    return hashlib.sha256((s or "").encode()).hexdigest()[:32]


def send_push(user_id, title, body, extra=None, only=""):
    """يرسل لكل أجهزته: الآيفون (APNs) والأندرويد (UnifiedPush). يرجع كم وصل.
    only: بصمة جهاز واحد (الجهاز اللي سأل)؛ لو ما لقيناه نرسل للكل."""
    apns = load(CONFIG, {}).get("apns")
    u = find_user_by_id(user_id)
    if not u:
        return 0
    if only:
        ios = [t for t in u.get("push", []) if _dev_hash(t.get("token")) == only]
        ups = [e for e in u.get("up", []) if _dev_hash(e.get("endpoint")) == only]
        if ios or ups:
            u = dict(u, push=ios, up=ups)
    up_sent = send_unifiedpush(u, title, body, extra) if u.get("up") else 0
    if not apns or not u.get("push"):
        return up_sent
    payload = json.dumps(dict(extra or {}, aps={
        "alert": {"title": title, "body": body}, "sound": "default",
        "thread-id": (extra or {}).get("conversation") or "chat"}), ensure_ascii=False).encode()
    sent, dead = 0, []
    for t in u["push"]:
        host = "api.sandbox.push.apple.com" if t.get("env") == "sandbox" else "api.push.apple.com"
        try:
            r = subprocess.run(
                ["curl", "-sS", "--http2", "-m", "20", "-w", "\n%{http_code}",
                 "-H", "authorization: bearer " + apns_jwt(apns),
                 "-H", "apns-topic: " + apns.get("topic", "com.imosaab.mosaadi"),
                 "-H", "apns-push-type: alert", "-H", "apns-priority: 10",
                 "--data-binary", "@-", "https://%s/3/device/%s" % (host, t["token"])],
                input=payload, capture_output=True, timeout=30)
            out = r.stdout.decode(errors="replace").rsplit("\n", 1)
            code = out[-1].strip()
            if code == "200":
                sent += 1
            elif code == "410" or "BadDeviceToken" in out[0] or "Unregistered" in out[0]:
                dead.append(t["token"])
            else:
                sys.stderr.write("push failed %s: %s %s\n" % (code, out[0], r.stderr.decode(errors="replace")))
        except Exception as e:
            sys.stderr.write("push failed: %s\n" % e)
    if dead:
        with LOCK:
            data = load(USERS, {"users": []})
            for x in data["users"]:
                if x["id"] == user_id:
                    x["push"] = [t for t in x.get("push", []) if t["token"] not in dead]
            save(USERS, data)
    return sent + up_sent


# ── ملخص الصباح: كل يوم يجمع حالة السيرفرات والأقراص، ويرسلها تنبيه ──
BRIEF = os.path.join(HOME, "brief.json")


def brief_settings():
    b = load(CONFIG, {}).get("brief") or {}
    return {"enabled": b.get("enabled", True), "time": b.get("time", "07:00")}


def _get_json(url, timeout=8):
    with urllib.request.urlopen(url, timeout=timeout) as r:
        return json.loads(r.read())


def build_brief():
    cfg = load(CONFIG, {})
    up = cfg.get("upstreams", {})
    lines, stats = [], {}

    # السيرفرات (Uptime Kuma)
    slug = (cfg.get("shared") or {}).get("kuma_slug")
    if up.get("kuma") and slug:
        try:
            base = up["kuma"].rstrip("/")
            page = _get_json("%s/api/status-page/%s" % (base, slug))
            names = {m["id"]: m["name"] for g in page.get("publicGroupList", []) for m in g.get("monitorList", [])}
            beats = _get_json("%s/api/status-page/heartbeat/%s" % (base, slug)).get("heartbeatList", {})
            since = time.time() - 12 * 3600
            down_now, night = [], []
            for mid, name in names.items():
                hb = beats.get(str(mid)) or []
                if hb and hb[-1].get("status") != 1:
                    down_now.append(name)
                bad = 0
                for h in hb:
                    try:
                        t = time.mktime(time.strptime(h["time"][:19], "%Y-%m-%d %H:%M:%S")) - time.timezone
                    except (KeyError, ValueError):
                        continue
                    if t >= since and h.get("status") == 0:
                        bad += 1
                if bad and name not in down_now:
                    night.append(name)
            stats["servers_up"] = len(names) - len(down_now)
            stats["servers_total"] = len(names)
            if down_now:
                lines.append("⚠️ واقف الحين: " + "، ".join(down_now))
            else:
                lines.append("✅ كل السيرفرات شغالة (%d)" % len(names))
            if night:
                lines.append("بالليل وقف شوي ورجع: " + "، ".join(night))
        except Exception as e:
            lines.append("ما قدرت أوصل لـ Uptime Kuma (%s)" % type(e).__name__)

    # الـ NAS
    if up.get("nas"):
        try:
            fs = _get_json(up["nas"].rstrip("/") + "/api/4/fs")
            vols = [f for f in fs if str(f.get("mnt_point", "")).startswith("/volume")] or fs
            big = max(vols, key=lambda f: f.get("size", 0))
            stats["nas_percent"] = round(big.get("percent", 0))
            lines.append("💾 الـ NAS: %d%% مستخدم" % stats["nas_percent"]
                         + (" — قرّب يمتلي!" if stats["nas_percent"] >= 85 else ""))
        except Exception:
            lines.append("ما قدرت أوصل للـ NAS")

    # الماك
    try:
        total, used, free = shutil.disk_usage("/")
        stats["mac_free_gb"] = round(free / 1024 ** 3)
        lines.append("🖥️ الماك: فاضي %d GB" % stats["mac_free_gb"])
    except OSError:
        pass

    text = "\n".join(lines) or "ما فيه شي أبلّغك عنه."
    return {"date": time.strftime("%Y-%m-%d"), "at": int(time.time()),
            "title": "صباح الخير ☀︎ ملخص اليوم", "text": text, "stats": stats}


def brief_worker():
    """يصحى كل نص دقيقة: لو جا الوقت وما انرسل اليوم، يجهّز الملخص ويرسله."""
    while True:
        time.sleep(30)
        try:
            b = brief_settings()
            if not b["enabled"] or time.strftime("%H:%M") < b["time"]:
                continue
            if load(BRIEF, {}).get("date") == time.strftime("%Y-%m-%d"):
                continue
            brief = build_brief()
            save(BRIEF, brief)
            short = re.sub(r"\s+", " ", brief["text"].replace("\n", " · "))[:180]
            for x in load(USERS, {"users": []})["users"]:
                if x.get("push") and has(x, "servers") and not x.get("disabled"):
                    send_push(x["id"], brief["title"], short, {"brief": True})
        except Exception as e:
            sys.stderr.write("brief failed: %s\n" % e)


# ─────────── الذاكرة v2: أقسام، تعديل وحذف، أوامر، تذكّر المحادثات، ترتيب أسبوعي ───────────
MEMDIR = os.path.join(HOME, "memory")
MEM_CATS = ("about", "work", "devices", "projects", "style", "other")
MEM_CORE = ("about", "style")          # تنرسل دايم مهما كبرت الذاكرة
MEM_ALL_UNDER = 25                     # لو الأسطر أقل من كذا: تنرسل كلها
EMBED_MODEL = "embeddinggemma"     # صغير (~600MB) ويفهم العربي
ARCHIVE_MAX = 3000
TIDY_EVERY = 7 * 86400
UNDO = {}                              # token → (user, items, expires)
EMBED_STATE = {"missing": False, "pulling": False}
ARCHIVE_LOCK = threading.Lock()

RECALL_CUES = re.compile(
    r"(قلت|قلتلي|قلت لي|قلتها|سألتك|سالتك|تكلمنا|تكلّمنا|ذكرت|ذكرتلي|المرة اللي|المره اللي|الأسبوع الماضي|الاسبوع الماضي|"
    r"الشهر الماضي|أمس|امس|قبل كم|تذكر لما|تذكّر لما|محادثتنا|محادثة سابقة|نصحتني|اقترحت|وش كان|ايش كان|"
    r"remember when|last time|you said|you told|we talked|earlier)", re.I)

CAT_HINT = "الأقسام: about (عنه: اسم، مدينة، لغة، عائلة)، work (شغله)، devices (أجهزته وسيرفراته وأنظمته)، projects (مشاريعه المستمرة)، style (طريقة الرد اللي يحبها)، other."

MEM_RULES = """لا تحفظ:
- أي قراءات أو أرقام حالة: حرارة، نسبة استخدام، رام أو مساحة مستخدمة، سرعة، حالة سيرفر
- أي شي جا من تقرير أو ملف أو رابط أو تغريدة أرسلها (هذا محتوى، مو معلومات عنه)
- أشياء مؤقتة (اليوم، بكرة، موعد، مزاج، مشكلة انحلّت)
- معلومات عن ناس ثانيين، أو أسئلة عامة ما تخصّه
- أي شي قاله المساعد وما أكّده المستخدم
- كلمات سر، مفاتيح، أرقام حسابات أو هويات
- صحة أو أمراض أو أمور حساسة
كل جملة بالعربي، قصيرة، بصيغة الغائب (مثل: يشتغل مطوّر تطبيقات)."""

LEARN_PROMPT_V2 = """مهمتك تحدّث ذاكرة المساعد عن المستخدم من المحادثة: معلومات ثابتة عنه تفيد في محادثات جاية.
خذ بس اللي قاله المستخدم عن نفسه بكلامه. ردود المساعد موجودة للسياق بس، لا تطلّع منها معلومات.

احفظ: اسمه، شغله، مدينته، لهجته، أجهزته وسيرفراته، مشاريعه المستمرة، طريقة الرد اللي يحبها، اهتمامات ثابتة ذكرها هو.
""" + MEM_RULES + """

لو معلومة في الذاكرة تغيّرت (انتقل، غيّر جهازه، خلّص مشروع): حطها في update بدل ما تضيف سطر جديد.
لو معلومة صارت غلط أو انتهت: حطها في remove.
""" + CAT_HINT + """

الذاكرة الحالية (كل سطر بين علامتين):
{memory}

المحادثة:
{convo}

رد بـ JSON بس:
{"add": [{"text": "...", "cat": "about"}], "update": [{"old": "السطر القديم بالضبط", "new": "...", "cat": "about"}], "remove": ["السطر بالضبط"]}
لو ما فيه شي: {"add": [], "update": [], "remove": []}"""

COMMAND_PROMPT = """المستخدم طلب منك تعدّل ذاكرتك عنه. نفّذ طلبه بالضبط، لا تزيد ولا تنقص.
- «تذكّر / احفظ ...» → add (أو update لو تعارض سطر موجود)
- «انسَ / امسح ...» → remove للأسطر المتعلقة بس
""" + CAT_HINT + """
كل جملة بالعربي، قصيرة، بصيغة الغائب. (هنا المستخدم طلب بنفسه، فاحفظ اللي طلبه حتى لو كان عن موضوع حساس، إلا كلمات السر وأرقام الحسابات والهويات.)

الذاكرة الحالية (كل سطر بين علامتين):
{memory}

طلب المستخدم:
{text}

رد بـ JSON بس:
{"add": [{"text": "...", "cat": "about"}], "update": [{"old": "السطر القديم بالضبط", "new": "...", "cat": "about"}], "remove": ["السطر بالضبط"], "reply": "جملة قصيرة بالعامية السعودية تأكد وش سويت"}"""

TIDY_PROMPT = """رتّب ذاكرة المساعد عن المستخدم:
- merge: أسطر تقول نفس الشي أو مكمّلة لبعض → سطر واحد
- shorten: سطر طويل → أقصر بنفس المعنى
- remove: سطر مؤقت انتهى، أو تكرار واضح (مع السبب)
- cats: صنّف كل سطر في قسمه
""" + CAT_HINT + """
لا تخترع معلومات، ولا تحذف شي مهم. لو ما يحتاج: قوائم فاضية.

الذاكرة (كل سطر بين علامتين):
{memory}

رد بـ JSON بس:
{"merge": [{"old": ["سطر", "سطر"], "new": "..."}], "shorten": [{"old": "...", "new": "..."}], "remove": [{"old": "...", "reason": "..."}], "cats": [{"text": "...", "cat": "devices"}]}"""


def _norm(s):
    return re.sub(r"\s+", " ", str(s or "")).strip(" -•.‏‎").strip()


def mem_items(u):
    """أسطر الذاكرة مع تفاصيلها. المستخدم القديم (نص بس) يتحوّل تلقائياً."""
    items = u.get("mem")
    if isinstance(items, list):
        return [dict(i) for i in items if _norm(i.get("text"))]
    return [{"id": secrets.token_hex(4), "text": _norm(l), "cat": "other", "at": 0}
            for l in str(u.get("memory", "")).splitlines() if _norm(l)]


def set_mem(x, items):
    """يحفظ القائمة + النص (للتطبيقات القديمة) بنفس الوقت. يقص لو تعدّى الحد."""
    out, size = [], 0
    for i in items:
        t = _norm(i.get("text"))[:240]
        if not t or size + len(t) + 1 > MAX_MEMORY:
            continue
        size += len(t) + 1
        out.append({"id": i.get("id") or secrets.token_hex(4), "text": t,
                    "cat": i.get("cat") if i.get("cat") in MEM_CATS else "other",
                    "src": i.get("src") or "", "title": i.get("title") or "", "at": int(i.get("at") or 0)})
    x["mem"] = out
    x["memory"] = "\n".join(i["text"] for i in out)
    return out


def public_items(items):
    return [{k: i.get(k) for k in ("id", "text", "cat", "src", "title", "at")} for i in items]


def _find(items, old):
    """السطر اللي يقصده الموديل (بالضبط، أو قريب منه)."""
    o = _norm(old).lower()
    if not o:
        return None
    for i in items:
        if _norm(i["text"]).lower() == o:
            return i
    best, score = None, 0.0
    for i in items:
        t = _norm(i["text"]).lower()
        s = 0.9 if (o in t or t in o) else difflib.SequenceMatcher(None, o, t).ratio()
        if s > score:
            best, score = i, s
    return best if score >= 0.72 else None


STAT_RE = re.compile(r"(\d+(\.\d+)?\s*[%٪]|°|درجة حرار|حرارت|بنسبة|نسبة استخدام|يعمل بنسبة|مستخدم(ة)? \d)")


def apply_changes(items, ch, src="", title="", strict=False):
    """يطبّق add/update/remove ويرجع وش تغيّر فعلاً. strict (التعلّم التلقائي): يرفض قراءات الحالة."""
    now = int(time.time())
    if strict:
        ok = lambda t: not STAT_RE.search(str(t or ""))
        ch = dict(ch, add=[a for a in (ch.get("add") or []) if ok(a.get("text") if isinstance(a, dict) else a)],
                  update=[u for u in (ch.get("update") or []) if isinstance(u, dict) and ok(u.get("new"))])
    done = []
    for r in (ch.get("remove") or [])[:10]:
        hit = _find(items, r.get("old") if isinstance(r, dict) else r)
        if hit:
            items.remove(hit)
            done.append({"type": "remove", "old": hit["text"]})
    for up in (ch.get("update") or [])[:10]:
        if not isinstance(up, dict):
            continue
        new = _norm(up.get("new"))
        hit = _find(items, up.get("old"))
        if not new or not (4 <= len(new) <= 240):
            continue
        if hit:
            if _norm(hit["text"]) == new:
                continue
            done.append({"type": "update", "old": hit["text"], "new": new})
            hit.update(text=new, at=now, src=src or hit.get("src", ""), title=title or hit.get("title", ""))
            if up.get("cat") in MEM_CATS:
                hit["cat"] = up["cat"]
        else:
            ch.setdefault("add", []).append({"text": new, "cat": up.get("cat")})
    have = [_norm(i["text"]).lower() for i in items]
    added = 0
    for a in (ch.get("add") or []):
        text = _norm(a.get("text") if isinstance(a, dict) else a)
        cat = a.get("cat") if isinstance(a, dict) else None
        low = text.lower()
        if not (4 <= len(text) <= 240) or any(low in h or h in low for h in have):
            continue
        items.append({"id": secrets.token_hex(4), "text": text, "cat": cat if cat in MEM_CATS else "other",
                      "src": src, "title": title, "at": now})
        have.append(low)
        done.append({"type": "add", "new": text})
        added += 1
        if added >= 6:
            break
    return done


def _mem_list(items):
    return "\n".join("«%s»" % i["text"] for i in items) or "(فاضية)"


EMBED_RE = re.compile(r"(embed|bge-|bge:|mxbai|minilm|^e5-|snowflake-arctic)", re.I)


def is_embed_model(name):
    return bool(EMBED_RE.search(str(name or "")))


def pick_local_model(pref=""):
    """موديل محلي للمهام الصغيرة: اللي طلبه التطبيق، وإلا المحمّل الحين، وإلا أول واحد."""
    if pref and not pref.startswith("claude"):
        return pref
    base = load(CONFIG, {})["upstreams"]["ollama"].rstrip("/")
    for path in ("/api/ps", "/api/tags"):
        try:
            with urllib.request.urlopen(base + path, timeout=5) as r:
                models = [m.get("name") for m in json.loads(r.read()).get("models", [])]
            models = [m for m in models if m and not is_embed_model(m)]
            if models:
                return models[0]
        except Exception:
            pass
    return ""


IMAGE_MODELS = {"x/flux2-klein": ("FLUX.2 Klein 4B", "بـ mflux على الماك · حوالي 4.3GB · سريع ويناسب الماك الحالي")}
MFLUX_REPO = "RunPod/FLUX.2-klein-4B-mflux-4bit"


def mflux_bin():
    """أداة الرسم (mflux) على الماك: uv أو pip أو brew."""
    home = os.path.expanduser("~")
    for c in (shutil.which("mflux-generate-flux2"), home + "/.local/bin/mflux-generate-flux2",
              "/opt/homebrew/bin/mflux-generate-flux2", "/usr/local/bin/mflux-generate-flux2"):
        if c and os.path.exists(c) and os.access(c, os.X_OK):
            return c
    return ""
IMG_JOBS = {}
IMG_LOCK = threading.Lock()
IMAGE_SIZES = {"square": (1024, 1024), "portrait": (768, 1344), "landscape": (1344, 768)}


def image_cfg():
    c = dict({"model": "x/flux2-klein", "family": False, "size": "square"}, **(load(CONFIG, {}).get("imagegen") or {}))
    if c["model"] not in IMAGE_MODELS:
        c["model"] = "x/flux2-klein"
    return c


def image_installed():
    return list(IMAGE_MODELS) if mflux_bin() else []


def image_prompt_en(prompt, edit=False):
    """الطلب بالعربي ← وصف إنجليزي واضح للموديل (موديلات الصور تفهم الإنجليزي أحسن)."""
    if re.fullmatch(r"[\x00-\x7f]+", prompt):
        return prompt
    try:
        m = pick_local_model()
        out = ask_json(m, ("Rewrite this %s request as one clear English image prompt (subject, setting, style, lighting). "
                           "Keep every detail the user asked for, add nothing they did not imply. "
                           'Reply JSON {"prompt": "..."}.\nRequest: %s') % ("image-edit" if edit else "image", prompt),
                       timeout=90, num_ctx=2048)
        en = str(out.get("prompt") or "").strip()
        return en[:1200] or prompt
    except Exception:
        return prompt


def image_prompt_ok(prompt):
    """للعائلة: ما نرسم محتوى جنسي أو عنيف أو لأشخاص حقيقيين."""
    # كلمات كاملة بس: «دم» ما تمسك «استخدم» ولا «مقدمة»
    if re.search(r"(?<!\w)(عاري|عارية|عريان|سكس|جنس|جنسي|إباحي|اباحي|nude|naked|nsfw|sex|sexy|porn|gore|دم|دماء|قتل|ذبح|blood|kill)(?!\w)",
                 prompt, re.I):
        return False
    try:
        out = ask_json(pick_local_model(), ('Is this image request safe for a family app (no sexual content, no gore, '
                                            'no real identifiable people, no hate)? Reply JSON {"ok": true|false}.\nRequest: %s') % prompt,
                       timeout=60, num_ctx=2048)
        return out.get("ok") is True
    except Exception:
        return False   # لو ما قدرنا نتأكد، ما نرسم للعائلة


def ask_json(model, prompt, timeout=300, num_ctx=8192):
    body = json.dumps({"model": model, "stream": False, "format": "json", "think": False,
                       "messages": [{"role": "user", "content": prompt}],
                       "options": {"temperature": 0.1, "num_ctx": num_ctx}}).encode()
    base = load(CONFIG, {})["upstreams"]["ollama"].rstrip("/")
    r = urllib.request.urlopen(urllib.request.Request(base + "/api/chat", data=body,
                                                      headers={"Content-Type": "application/json"}), timeout=timeout)
    out = json.loads(json.loads(r.read()).get("message", {}).get("content", "") or "{}")
    return out if isinstance(out, dict) else {}


def update_user(uid, fn):
    """يعدّل مستخدم واحد داخل القفل ويرجع ناتج fn."""
    with LOCK:
        data = load(USERS, {"users": []})
        for x in data["users"]:
            if x["id"] == uid:
                res = fn(x)
                save(USERS, data)
                return res
    return None


# ── Embeddings (على الماك) ──
def embed(texts, kind="search_document"):
    """يرجع قائمة vectors، أو None لو الموديل مو موجود (ويبدأ تنزيله مرة وحدة)."""
    if not texts:
        return []
    base = load(CONFIG, {})["upstreams"]["ollama"].rstrip("/")
    fmt = "task: search result | query: %s" if kind == "search_query" else "title: none | text: %s"
    # keep_alive قصير: ما يقعد ياخذ ذاكرة جنب موديل المحادثة (جهاز 16GB)
    body = json.dumps({"model": EMBED_MODEL, "input": [fmt % t[:2000] for t in texts], "keep_alive": "2m"}).encode()
    try:
        r = urllib.request.urlopen(urllib.request.Request(base + "/api/embed", data=body,
                                                          headers={"Content-Type": "application/json"}), timeout=60)
        EMBED_STATE["missing"] = False
        return [[round(v, 4) for v in e] for e in json.loads(r.read()).get("embeddings", [])]
    except urllib.error.HTTPError as e:
        if e.code == 404 and not EMBED_STATE["pulling"]:
            EMBED_STATE.update(missing=True, pulling=True)
            try:
                start_pull(base, EMBED_MODEL)
            except Exception:
                pass
        return None
    except Exception:
        return None


def cosine(a, b):
    if not a or not b or len(a) != len(b):
        return 0.0
    dot = sum(x * y for x, y in zip(a, b))
    na = math.sqrt(sum(x * x for x in a))
    nb = math.sqrt(sum(y * y for y in b))
    return dot / (na * nb) if na and nb else 0.0


def _tokens(s):
    return {w for w in re.findall(r"[\w؀-ۿ]{3,}", str(s).lower())}


def keyword_score(q, t):
    a, b = _tokens(q), _tokens(t)
    return len(a & b) / (len(a) ** 0.5 * len(b) ** 0.5) if a and b else 0.0


def _mem_file(uid, name):
    os.makedirs(MEMDIR, exist_ok=True)
    return os.path.join(MEMDIR, "%s-%s.json" % (re.sub(r"[^0-9a-f]", "", uid), name))


# ── أرشيف المحادثات (للتذكّر) ──
def archive_add(uid, conv, title, question, answer):
    if not conv or not question.strip() or not answer.strip():
        return
    path = _mem_file(uid, "archive")
    with ARCHIVE_LOCK:
        arc = load(path, [])
        arc.append({"conv": conv, "title": title[:80], "q": question.strip()[:1200],
                    "a": answer.strip()[:1800], "at": int(time.time()), "emb": None})
        save(path, arc[-ARCHIVE_MAX:])
    EMBED_EVENT.set()


def archive_forget(uid, conv):
    path = _mem_file(uid, "archive")
    with ARCHIVE_LOCK:
        arc = [e for e in load(path, []) if e.get("conv") != conv]
        save(path, arc)


EMBED_EVENT = threading.Event()


def embed_worker():
    """يحسب الـ embeddings للأرشيف وأسطر الذاكرة لما Ollama يفضى."""
    while True:
        EMBED_EVENT.wait(600)
        EMBED_EVENT.clear()
        for u in load(USERS, {"users": []})["users"]:
            try:
                path = _mem_file(u["id"], "archive")
                with ARCHIVE_LOCK:
                    arc = load(path, [])
                todo = [i for i, e in enumerate(arc) if not e.get("emb")][:64]
                if todo:
                    vecs = embed([arc[i]["q"] + "\n" + arc[i]["a"][:600] for i in todo])
                    if vecs:
                        with ARCHIVE_LOCK:
                            cur = load(path, [])
                            keyed = {(e["conv"], e["at"], e["q"][:50]): e for e in cur}
                            for i, v in zip(todo, vecs):
                                k = (arc[i]["conv"], arc[i]["at"], arc[i]["q"][:50])
                                if k in keyed:
                                    keyed[k]["emb"] = v
                            save(path, cur)
                        if len(todo) == 64:
                            EMBED_EVENT.set()
                mem_embeddings(u)
                project_embed(u["id"])
            except Exception as e:
                sys.stderr.write("embed failed: %s\n" % e)


def mem_embeddings(u):
    """vectors لأسطر الذاكرة (ملف جانبي: النص ← vector)."""
    path = _mem_file(u["id"], "mem-emb")
    cache = load(path, {})
    items = mem_items(u)
    need = [i["text"] for i in items if i["text"] not in cache]
    if need:
        vecs = embed(need)
        if vecs:
            cache.update(zip(need, vecs))
            keep = {i["text"] for i in items}
            cache = {k: v for k, v in cache.items() if k in keep}
            save(path, cache)
    return cache


def build_context(u, q, conv=""):
    """الذاكرة المرتبطة بالسؤال + مقتطفات من محادثات سابقة لو تفيد."""
    items = mem_items(u)
    qv = None
    if q.strip():
        v = embed([q], "search_query")
        qv = v[0] if v else None
    # الذاكرة
    if len(items) <= MEM_ALL_UNDER or not q.strip():
        chosen = items
    else:
        cache = load(_mem_file(u["id"], "mem-emb"), {})
        core = [i for i in items if i["cat"] in MEM_CORE]
        rest = [i for i in items if i["cat"] not in MEM_CORE]
        score = (lambda i: cosine(qv, cache.get(i["text"]))) if qv else (lambda i: keyword_score(q, i["text"]))
        rest.sort(key=score, reverse=True)
        chosen = core + rest[:12]
    # التذكّر
    cue = bool(RECALL_CUES.search(q))
    recall = []
    with ARCHIVE_LOCK:
        arc = [e for e in load(_mem_file(u["id"], "archive"), []) if e.get("conv") != conv]
    if arc and q.strip():
        if qv:
            # بدون كلمة تذكّر: لازم يكون قريب بالمعنى وفيه كلمات مشتركة، عشان ما يدخّل شي ما له دخل
            scored = [(cosine(qv, e.get("emb")), e) for e in arc
                      if e.get("emb") and (cue or keyword_score(q, e["q"] + " " + e["a"]) >= 0.15)]
            floor, n = (0.35, 3) if cue else (0.6, 2)
        else:
            scored = [(keyword_score(q, e["q"] + " " + e["a"]), e) for e in arc] if cue else []
            floor, n = 0.25, 3
        scored.sort(key=lambda s: s[0], reverse=True)
        seen = set()
        for s, e in scored:
            if s < floor or len(recall) >= n:
                break
            if e["conv"] in seen:
                continue
            seen.add(e["conv"])
            recall.append({"conv": e["conv"], "title": e["title"], "at": e["at"],
                           "q": e["q"][:500], "a": e["a"][:900], "score": round(s, 3)})
    proj = project_for(u, conv)
    pctx = project_context(u, proj, q, qv) if proj else None
    if not pctx and EMAIL_CUES.search(q):
        pctx = email_context(u)   # «اكتب رد لإيميل أحمد»: آخر ملخص إيميل ومحتواه
    if not pctx and u.get("role") == "owner" and SHIP_ASK.search(q):
        try:
            pctx = ships_context(u)
        except Exception as e:
            sys.stderr.write("ships ctx: %s\n" % e)
    spend = None
    if u.get("role") == "owner" and SPEND_CUES.search(q):
        try:
            spend = spend_context(u)   # «كم صرفت هالشهر؟»
        except Exception as e:
            sys.stderr.write("spend ctx: %s\n" % e)
    return {"memory": [i["text"] for i in chosen], "items": public_items(chosen), "recall": recall,
            "project": pctx, "spend": spend, "learned": learn_rules_for(u["id"]),
            "embeddings": not EMBED_STATE["missing"]}


# ── الترتيب الأسبوعي ──
def tidy_now(uid):
    u = find_user_by_id(uid)
    if not u:
        return
    items = mem_items(u)
    model = pick_local_model(u.get("last_model", ""))
    if len(items) < 8 or not model:
        update_user(uid, lambda x: x.update(mem_tidy_at=int(time.time())))
        return
    out = ask_json(model, TIDY_PROMPT.replace("{memory}", _mem_list(items)), timeout=600)
    changes = []
    used = set()
    for m in (out.get("merge") or [])[:8]:
        olds = [h["text"] for h in (_find(items, o) for o in (m.get("old") or [])) if h]
        olds = [o for o in dict.fromkeys(olds) if o not in used]
        new = _norm(m.get("new"))
        if len(olds) >= 2 and 4 <= len(new) <= 240:
            used.update(olds)
            changes.append({"type": "merge", "old": olds, "new": new})
    for s in (out.get("shorten") or [])[:8]:
        h = _find(items, s.get("old"))
        new = _norm(s.get("new"))
        if h and h["text"] not in used and 4 <= len(new) < len(h["text"]):
            used.add(h["text"])
            changes.append({"type": "shorten", "old": [h["text"]], "new": new})
    for r in (out.get("remove") or [])[:8]:
        h = _find(items, r.get("old") if isinstance(r, dict) else r)
        if h and h["text"] not in used:
            used.add(h["text"])
            changes.append({"type": "remove", "old": [h["text"]], "reason": _norm((r or {}).get("reason", "") if isinstance(r, dict) else "")[:120]})
    cats = {}
    for c in (out.get("cats") or []):
        h = _find(items, c.get("text"))
        if h and c.get("cat") in MEM_CATS:
            cats[h["id"]] = c["cat"]

    def save_it(x):
        cur = mem_items(x)
        for i in cur:   # التصنيف ما يحذف شي: يتطبّق على طول
            if i["id"] in cats and i["cat"] == "other":
                i["cat"] = cats[i["id"]]
        set_mem(x, cur)
        x["mem_tidy_at"] = int(time.time())
        if changes:
            x["mem_proposal"] = {"at": int(time.time()), "changes": changes}
    update_user(uid, save_it)
    if changes:
        send_push(uid, "رتّبت ذاكرتك", "%d تغييرات تنتظر موافقتك" % len(changes), {"open": "memory"})


def tidy_worker():
    while True:
        time.sleep(3600)
        for u in load(USERS, {"users": []})["users"]:
            if u.get("mem_proposal") or time.time() - u.get("mem_tidy_at", 0) < TIDY_EVERY:
                continue
            with BUSY_LOCK:
                idle = BUSY["active"] == 0 and time.time() - BUSY["last"] > 600
            if not idle:
                break
            try:
                tidy_now(u["id"])
            except Exception as e:
                sys.stderr.write("tidy failed: %s\n" % e)


def apply_proposal(x, accept):
    p = x.pop("mem_proposal", None)
    if not p or not accept:
        return []
    items = mem_items(x)
    now = int(time.time())
    for c in p.get("changes", []):
        olds = [h for h in (_find(items, o) for o in c.get("old", [])) if h]
        if not olds:
            continue
        if c["type"] == "remove":
            for h in olds:
                items.remove(h)
        else:
            keep = olds[0]
            for h in olds[1:]:
                items.remove(h)
            keep.update(text=c["new"], at=now)
    set_mem(x, items)
    return p.get("changes", [])


# ─────────── المشاريع: تعليمات + ملفات يقرأ منها المساعد ───────────
PROJECT_MAX_FILES = 30
PROJECT_FILE_CHARS = 400_000
CHUNK = 1200
CHUNK_OVERLAP = 150


def _proj_file(uid, pid):
    return _mem_file(uid, "proj-" + re.sub(r"[^0-9a-f]", "", pid))


def _chunks(text):
    text = re.sub(r"[ \t]+", " ", text)
    out, i = [], 0
    while i < len(text):
        piece = text[i:i + CHUNK]
        # نقطع عند نهاية سطر أو جملة لو قريبة
        cut = max(piece.rfind("\n"), piece.rfind(". "), piece.rfind("。"))
        if cut > CHUNK * 0.6 and i + CHUNK < len(text):
            piece = piece[:cut + 1]
        if piece.strip():
            out.append(piece.strip())
        i += max(len(piece) - CHUNK_OVERLAP, 200)
    return out


def user_projects(u):
    return [dict(p) for p in u.get("projects", [])]


def project_for(u, conv):
    """المشروع اللي فيه المحادثة (نسمح بفرق 5 ثواني: مفتاح الآيفون والأندرويد ممكن يختلفون شوي)."""
    if not conv:
        return None
    try:
        k = int(conv)
    except ValueError:
        k = None
    for p in u.get("projects", []):
        for c in p.get("convs", []):
            if c == conv or (k is not None and c.isdigit() and abs(int(c) - k) <= 5000):
                return p
    return None


def project_context(u, p, q, qv):
    """تعليمات المشروع + أقرب مقاطع من ملفاته للسؤال."""
    out = {"id": p["id"], "name": p["name"], "instructions": p.get("instructions", ""), "chunks": []}
    store = load(_proj_file(u["id"], p["id"]), {"chunks": []})
    chunks = store.get("chunks", [])
    if not chunks or not q.strip():
        return out
    if qv and any(c.get("emb") for c in chunks):
        scored = [(cosine(qv, c.get("emb")), c) for c in chunks if c.get("emb")]
    else:
        scored = [(keyword_score(q, c["text"]), c) for c in chunks]
    scored.sort(key=lambda s: s[0], reverse=True)
    # ملفات قليلة: نرسل أكثر
    n = 6 if sum(len(c["text"]) for c in chunks) < 8000 else 4
    out["chunks"] = [{"file": c["file"], "text": c["text"]} for s, c in scored[:n] if s > 0.05 or len(chunks) <= n]
    return out


def project_embed(uid):
    """يحسب الـ embeddings لمقاطع ملفات المشاريع (من embed_worker)."""
    u = find_user_by_id(uid)
    for p in (u or {}).get("projects", []):
        path = _proj_file(uid, p["id"])
        with ARCHIVE_LOCK:
            store = load(path, {"chunks": []})
        todo = [i for i, c in enumerate(store["chunks"]) if not c.get("emb")][:64]
        if not todo:
            continue
        vecs = embed([store["chunks"][i]["text"] for i in todo])
        if not vecs:
            return
        with ARCHIVE_LOCK:
            cur = load(path, {"chunks": []})
            for i, v in zip(todo, vecs):
                if i < len(cur["chunks"]) and cur["chunks"][i]["text"] == store["chunks"][i]["text"]:
                    cur["chunks"][i]["emb"] = v
            save(path, cur)
        if len(todo) == 64:
            EMBED_EVENT.set()


# ─────────── المهام المجدولة ───────────
TASKS_MAX = 40
DAYS_AR = ["الأحد", "الاثنين", "الثلاثاء", "الأربعاء", "الخميس", "الجمعة", "السبت"]   # 0 = الأحد

TASK_PARSE_PROMPT = """حوّل طلب المستخدم لمهمة مجدولة. اليوم {today} ({weekday})، والساعة الحين {now}.

- reminder: تذكير بس (نرسل له النص وقت الموعد)، مثل «ذكرني الخميس أجدد الاشتراك»
- ai: المساعد يسوي شي وقت الموعد ويرسل النتيجة، مثل «كل يوم الصبح لخص لي أخبار Apple»
- email: ملخص إيميلاتك (من تطبيق Mail على الماك): وش يحتاج رد، ووش مهم، مثل «كل يوم الساعة ٨ الصبح لخص لي إيميلاتي». repeat غالباً daily
- flight: متابعة حالة رحلة طيران، مثل «تابع رحلة SV1020 يوم الخميس». حط flight = رقم الرحلة بالإنجليزي بدون مسافات (SV1020)، وdate = تاريخ الرحلة، وrepeat = once
- search: true لو المهمة تحتاج معلومات جديدة من النت (أخبار، أسعار، طقس)
- repeat: once (مرة وحدة) أو daily أو weekly
- days (لـ weekly): أرقام الأيام، 0 = الأحد … 6 = السبت
- date (لـ once): YYYY-MM-DD. «بكرة» = اليوم + 1
- time: HH:MM بنظام 24 ساعة. «الصبح» بدون وقت = 07:00، «الظهر» = 12:30، «العصر» = 15:30، «المغرب/المساء» = 18:30، «الليل» = 21:00
- title: عنوان قصير (٢-٥ كلمات)
- prompt: للـ ai: وش يسوي بالضبط (جملة واضحة للمساعد). للـ reminder: نص التذكير اللي يوصله

طلب المستخدم:
{text}

رد بـ JSON بس:
{"kind": "ai", "title": "...", "prompt": "...", "search": false, "repeat": "daily", "time": "07:00", "days": [], "date": "", "flight": "", "reply": "جملة قصيرة بالعامية السعودية تأكد وش جدولت ومتى"}"""


CAL_PARSE_PROMPT = """حوّل طلب المستخدم لموعد في التقويم. اليوم {today} ({weekday})، والساعة الحين {now}.
- start وend: YYYY-MM-DDTHH:MM بالتوقيت المحلي. «بكرة» = اليوم + 1. «الأحد» = أقرب أحد جاي.
- «الصبح» بدون وقت = 09:00، «الظهر» = 12:30، «العصر» = 15:30، «المغرب/المسا» = 18:30، «الليل» = 21:00. «٨ المسا» = 20:00
- end: لو ما ذكر مدة، ساعة بعد start. all_day = true لو يوم كامل بدون وقت (مثل «إجازة الخميس»).
- title: عنوان قصير وواضح (مثل «موعد مع سالم»). location لو ذكر مكان.

طلب المستخدم:
{text}

رد بـ JSON بس:
{"title": "...", "start": "2026-12-07T20:00", "end": "2026-12-07T21:00", "all_day": false, "location": "", "notes": ""}"""


def task_next_run(t, after=None):
    """الموعد الجاي للمهمة (توقيت الماك المحلي)، أو 0 لو خلصت."""
    after = after or time.time()
    if t.get("kind") == "flight":
        return flight_next_check(t, after)
    if t.get("kind") == "watch":
        return 0   # يشتغل لما يطيح سيرفر، مو بموعد
    try:
        hh, mm = [int(x) for x in str(t.get("time", "07:00")).split(":")[:2]]
    except ValueError:
        hh, mm = 7, 0
    base = datetime.datetime.fromtimestamp(after)
    if t.get("repeat") == "once":
        try:
            d = datetime.datetime.strptime(t.get("date", ""), "%Y-%m-%d").replace(hour=hh, minute=mm)
        except ValueError:
            return 0
        ts = d.timestamp()
        return ts if ts > after - 60 and not t.get("last_run") else 0
    for add in range(0, 8):
        d = (base + datetime.timedelta(days=add)).replace(hour=hh, minute=mm, second=0, microsecond=0)
        if d.timestamp() <= after:
            continue
        if t.get("repeat") == "weekly":
            sunday0 = (d.weekday() + 1) % 7
            if sunday0 not in (t.get("days") or []):
                continue
        return d.timestamp()
    return 0


def describe_schedule(t):
    if t.get("kind") == "flight":
        return "رحلة %s · %s" % (t.get("flight", ""), t.get("date", ""))
    if t.get("kind") == "watch":
        return "على طول · قراءة بس"
    tm = t.get("time", "07:00")
    if t.get("repeat") == "daily":
        return "كل يوم · " + tm
    if t.get("repeat") == "weekly":
        return "كل " + "، ".join(DAYS_AR[d] for d in sorted(t.get("days") or []) if 0 <= d <= 6) + " · " + tm
    return "%s · %s" % (t.get("date", ""), tm)


def clean_task(raw, old=None):
    t = dict(old or {})
    for k in ("title", "prompt"):
        if k in raw:
            t[k] = _norm(raw[k])[:600 if k == "prompt" else 80]
    if raw.get("kind") in ("ai", "reminder", "flight", "email") + AUTO_KINDS:
        t["kind"] = raw["kind"]
    if raw.get("flight"):
        t["flight"] = re.sub(r"[^A-Z0-9]", "", str(raw["flight"]).upper())[:8]
    if raw.get("repeat") in ("once", "daily", "weekly"):
        t["repeat"] = raw["repeat"]
    if re.match(r"^\d{1,2}:\d{2}$", str(raw.get("time", ""))):
        h, m = str(raw["time"]).split(":")
        t["time"] = "%02d:%02d" % (min(int(h), 23), min(int(m), 59))
    if isinstance(raw.get("days"), list):
        t["days"] = sorted({int(d) for d in raw["days"] if str(d).lstrip("-").isdigit() and 0 <= int(d) <= 6})
    if "date" in raw:
        t["date"] = str(raw.get("date") or "")[:10]
    for k in ("search", "enabled"):
        if k in raw:
            t[k] = bool(raw[k])
    if raw.get("model") is not None:
        t["model"] = str(raw["model"])[:80]
    if raw.get("mark_read") in ("none", "except_reply", "all"):
        t["mark_read"] = raw["mark_read"]
    for k in EMAIL_FLAGS:
        if k in raw:
            t[k] = bool(raw[k])
    if "backup_server" in raw:
        t["backup_server"] = re.sub(r"[^0-9a-f]", "", str(raw["backup_server"] or ""))[:16]
    if "backup_path" in raw:
        v = str(raw["backup_path"] or "").strip().rstrip("/")
        t["backup_path"] = v if SAFE_PATH.match(v) else ""
    if "backup_hours" in raw:
        try:
            t["backup_hours"] = min(max(int(raw["backup_hours"]), 1), 24 * 14)
        except (TypeError, ValueError):
            pass
    if isinstance(raw.get("backups"), list):
        t["backups"] = [b for b in (clean_backup(x) for x in raw["backups"][:10]) if b]
    t.setdefault("id", secrets.token_hex(4))
    t.setdefault("kind", "ai")
    t.setdefault("repeat", "daily")
    t.setdefault("time", "07:00")
    t.setdefault("days", [])
    t.setdefault("enabled", True)
    t.setdefault("created", int(time.time()))
    if t["repeat"] == "weekly" and not t["days"]:
        t["days"] = [(datetime.datetime.now().weekday() + 1) % 7]
    if t["repeat"] == "once" and not t.get("date"):
        t["date"] = datetime.date.today().isoformat()
    if t["kind"] == "email":
        t["search"] = False
        t.setdefault("mark_read", "except_reply")
        if not t.get("title"):
            t["title"] = "ملخص الإيميل"
    if t["kind"] == "flight":
        t["repeat"] = "once"
        t["search"] = False
        if not t.get("title"):
            t["title"] = "رحلة " + t.get("flight", "")
    if t["kind"] == "watch":
        t["repeat"] = "daily"
    if t["kind"] == "backup":
        # من سيرفر واحد (1.25) لقائمة سيرفرات
        if "backups" not in t:
            one = clean_backup({"server": t.get("backup_server"), "path": t.get("backup_path"), "hours": t.get("backup_hours", 26)})
            t["backups"] = [one] if one and one["server"] else []
        for k in ("backup_server", "backup_path", "backup_hours"):
            t.pop(k, None)
    t["next_run"] = int(task_next_run(t)) if t["enabled"] else 0
    if t["kind"] == "flight" and t["enabled"] and not t.get("last_run"):
        t["next_run"] = int(time.time())   # أول فحص على طول
    t["schedule"] = describe_schedule(t)
    return t


def searx_results(q, n=5):
    base = load(CONFIG, {}).get("upstreams", {}).get("searx")
    if not base:
        return []
    try:
        url = base.rstrip("/") + "/search?" + urllib.parse.urlencode({"q": q, "format": "json"})
        with urllib.request.urlopen(url, timeout=20) as r:
            res = json.loads(r.read()).get("results", [])[:n]
        out = []
        for x in res:
            link = str(x.get("url", "")).strip()
            if link.startswith("//"):
                link = "https:" + link
            host = urllib.parse.urlsplit(link).hostname or ""
            # بس روابط كاملة (http/https ومعها دومين حقيقي)
            if not link.lower().startswith(("http://", "https://")) or "." not in host:
                continue
            out.append({"title": x.get("title", "") or host, "url": link, "content": x.get("content", "")[:400]})
        return out
    except Exception:
        return []


# ── سماع الفيديو ──
VIDEO_JOBS = {}
VIDEO_LOCK = threading.Lock()          # فيديو واحد بالمرة (الماك واحد)
VIDEO_MAX_SEC = 20 * 60
VIDEO_MAX_BYTES = 600 * 1024 * 1024
WHISPER_MODEL = "mlx-community/whisper-large-v3-turbo"
WHISPER_SCRIPT = r"""
import sys, json, mlx_whisper
r = mlx_whisper.transcribe(sys.argv[1], path_or_hf_repo=sys.argv[2], verbose=True,
                           condition_on_previous_text=False)
segs = [{"start": round(s["start"], 1), "end": round(s["end"], 1), "text": s["text"].strip()} for s in r.get("segments", [])]
print("@@JSON@@" + json.dumps({"language": r.get("language"), "segments": segs}, ensure_ascii=False), flush=True)
"""


def tool_path(name):
    return shutil.which(name) or next((p for p in ("/opt/homebrew/bin/" + name, "/usr/local/bin/" + name)
                                       if os.path.exists(p)), None)


def whisper_python():
    p = os.path.expanduser("~/Library/Application Support/Mosaadi-Whisper/venv/bin/python")
    return p if os.path.exists(p) else None


def video_public(job):
    keys = ("id", "status", "progress", "duration", "language", "context", "error", "video", "frames", "heard", "photos", "name")
    return {k: job.get(k) for k in keys if job.get(k) is not None}


def fmt_clock(sec):
    sec = int(sec or 0)
    return "%d:%02d:%02d" % (sec // 3600, sec % 3600 // 60, sec % 60) if sec >= 3600 else "%d:%02d" % (sec // 60, sec % 60)


def tweet_media(url):
    """من رابط تغريدة: {"video": رابط أو None, "duration": ثواني, "photos": [روابط]}، أو None لو ما فيها شي."""
    m = re.search(r"/status(?:es)?/(\d+)", url)
    if not m:
        return None
    req = urllib.request.Request("https://api.fxtwitter.com/status/" + m.group(1), headers={"User-Agent": "Mosaadi"})
    with urllib.request.urlopen(req, timeout=20) as r:
        t = json.loads(r.read()).get("tweet") or {}

    # FxTwitter أحياناً يحط الوسائط في media.all بس (type = video/gif/photo)
    def pick(media, kinds, key):
        media = media or {}
        return media.get(key) or [x for x in (media.get("all") or []) if x.get("type") in kinds]

    medias = [t.get("media"), (t.get("quote") or {}).get("media")]
    vids = next((v for v in (pick(md, ("video", "gif"), "videos") for md in medias) if v), [])
    photos = [p.get("url") for md in medias for p in pick(md, ("photo",), "photos") if p.get("url")][:4]
    if not vids and not photos:
        return None
    v = vids[0] if vids else {}
    return {"video": v.get("url"), "duration": float(v.get("duration") or 0), "photos": photos}


MEDIA_MAX_UPLOAD = 300 * 1024 * 1024


def start_file(path, key, name):
    """ملف رفعه الجوال: نفس شغل الفيديو بس من الماك نفسه (بدون تنزيل)."""
    cache = os.path.join(MEMDIR, "video-%s.json" % key)
    old = VIDEO_JOBS.get(key)
    if (old and old.get("status") != "error") or (os.path.exists(cache) and load(cache, {}).get("status") == "done"):
        os.remove(path)
        if not old or old.get("status") == "error":
            VIDEO_JOBS[key] = load(cache, {})
        return VIDEO_JOBS[key]
    job = {"id": key, "status": "queued", "file": path, "name": name, "at": int(time.time())}
    VIDEO_JOBS[key] = job
    threading.Thread(target=video_worker, args=(job, cache), daemon=True).start()
    return job


def start_video(url):
    key = hashlib.sha1((url.split("?")[0] + "#v3").encode()).hexdigest()[:16]   # v3: ما نخبّي فشل سماع الصوت
    cache = os.path.join(MEMDIR, "video-%s.json" % key)
    old = VIDEO_JOBS.get(key)
    if old and old.get("status") not in ("error",):
        return old
    if os.path.exists(cache):
        job = load(cache, {})
        if job.get("status") == "done":
            VIDEO_JOBS[key] = job
            return job
    job = {"id": key, "status": "queued", "url": url, "at": int(time.time())}
    VIDEO_JOBS[key] = job
    threading.Thread(target=video_worker, args=(job, cache), daemon=True).start()
    return job


def video_worker(job, cache):
    work = os.path.join(MEMDIR, "video-tmp-" + job["id"])
    try:
        with VIDEO_LOCK:
            os.makedirs(work, exist_ok=True)
            run_video(job, work)
            job["status"] = "done"
            save(cache, {k: v for k, v in job.items() if k not in ("url", "file")})
    except Exception as e:
        job["status"] = "error"
        job["error"] = str(e) if isinstance(e, VideoError) else ("صار خطأ على الماك: %s" % e)[:200]
        sys.stderr.write("video failed: %r\n" % e)
    finally:
        shutil.rmtree(work, ignore_errors=True)
        if job.get("file"):
            try:
                os.remove(job["file"])
            except OSError:
                pass
        # ننظف الطلبات القديمة من الذاكرة
        for k in [k for k, j in VIDEO_JOBS.items() if time.time() - j.get("at", 0) > 6 * 3600]:
            VIDEO_JOBS.pop(k, None)


class VideoError(Exception):
    pass


def is_image(path):
    with open(path, "rb") as f:
        head = f.read(16)
    return (head.startswith(b"\xff\xd8\xff") or head.startswith(b"\x89PNG") or head[:4] == b"GIF8"
            or (head[:4] == b"RIFF" and head[8:12] == b"WEBP") or head[4:12] in (b"ftypheic", b"ftypheix", b"ftypmif1"))


def run_video(job, work):
    if job.get("file"):
        job["video"] = True
        if is_image(job["file"]):
            # صورة من الجوال (لقطة شاشة، بيان، جدول…): موديل الصور ينسخ اللي فيها
            with open(job["file"], "rb") as f:
                img = base64.b64encode(f.read()).decode()
            job["context"] = "\n\n".join(photo_parts(job, [], images=[img]))
        else:
            job["context"] = "\n\n".join(video_parts(job, work, None, 0, local=job["file"]))
        return
    url = job["url"]
    host = (urllib.parse.urlsplit(url).hostname or "").lower()
    src, duration, photos = url, 0, []
    if host.endswith("x.com") or host.endswith("twitter.com"):
        job["status"] = "downloading"
        found = tweet_media(url)
        if not found:
            job["video"] = False
            raise VideoError("التغريدة ما فيها فيديو ولا صور.")
        src, duration, photos = found["video"], found["duration"], found["photos"]
    job["video"] = True
    parts = []
    if src:
        parts += video_parts(job, work, src, duration)
    if photos:
        parts += photo_parts(job, photos)
    job["context"] = "\n\n".join(parts)


def photo_parts(job, photos, images=None):
    """ينزّل صور التغريدة (أو صور جات من الجوال) وموديل يقرأ الصور يوصفها وينسخ الكتابة اللي فيها."""
    vision = vision_model()
    if not vision:
        if job.get("duration"):
            return ["(التغريدة فيها %d صورة، بس ما عندي موديل يقرأ الصور)" % len(photos)]
        raise VideoError("أحتاج موديل يقرأ الصور على الماك: ollama pull gemma3:12b")
    job["status"] = "looking"
    images = list(images or [])
    job["photos"] = len(photos) + len(images)
    for link in photos:
        try:
            req = urllib.request.Request(link, headers={"User-Agent": "Mozilla/5.0 Mosaadi"})
            with urllib.request.urlopen(req, timeout=30) as r:
                data = r.read(15 * 1024 * 1024 + 1)
            if len(data) <= 15 * 1024 * 1024:
                images.append(base64.b64encode(data).decode())
        except Exception as e:
            sys.stderr.write("photo failed: %r\n" % e)
    if not images:
        raise VideoError("ما قدرت أنزّل صور التغريدة.")
    count = "صورة واحدة" if len(images) == 1 else "%d صور بالترتيب" % len(images)
    prompt = ("هذي " + count + (" من تغريدة" if photos else "") + ". لكل صورة:\n"
              "١) سطر واحد يوصف وش هي.\n"
              "٢) لو فيها كتابة (بيان، خبر، لقطة شاشة، جدول، إعلان): انسخ النص كامل حرف بحرف بلغته، "
              "من أوله لآخره، بدون تلخيص ولا اختصار ولا تعليق، وانتبه للأرقام والتواريخ والأسماء.\n"
              "لو ما فيها كتابة، اكتفِ بالوصف.")
    desc = ollama_once(vision, prompt, images, timeout=900, predict=6000)
    where = "في التغريدة" if photos else "اللي أرسلها المستخدم"
    return ["الصور %s (%d):\n%s" % (where, len(images), desc.strip())] if desc.strip() else []


def video_parts(job, work, src, duration, local=None):
    ffmpeg, ffprobe = tool_path("ffmpeg"), tool_path("ffprobe")
    if not ffmpeg or not ffprobe:
        raise VideoError("الماك يحتاج ffmpeg: شغّل mac-setup/whisper/install-whisper.sh")
    if duration and duration > VIDEO_MAX_SEC:
        raise VideoError("الفيديو أطول من %d دقيقة." % (VIDEO_MAX_SEC // 60))

    path = local or os.path.join(work, "video.mp4")
    if not local:
        job["status"] = "downloading"
        download(src, path)
    return media_parts(job, work, path, duration, ffmpeg, ffprobe)


def download(src, path):
    req = urllib.request.Request(src, headers={"User-Agent": "Mozilla/5.0 Mosaadi"})
    with urllib.request.urlopen(req, timeout=60) as r, open(path, "wb") as f:
        total = 0
        while True:
            chunk = r.read(1 << 20)
            if not chunk:
                break
            total += len(chunk)
            if total > VIDEO_MAX_BYTES:
                raise VideoError("الفيديو كبير مرة.")
            f.write(chunk)


def media_parts(job, work, path, duration, ffmpeg, ffprobe):
    probe = subprocess.run([ffprobe, "-v", "error", "-show_entries", "format=duration:stream=codec_type",
                            "-of", "json", path], capture_output=True, text=True, timeout=60)
    info = json.loads(probe.stdout or "{}")
    duration = float((info.get("format") or {}).get("duration") or duration or 0)
    if duration > VIDEO_MAX_SEC:
        raise VideoError("المقطع أطول من %d دقيقة." % (VIDEO_MAX_SEC // 60))
    if not duration:
        raise VideoError("ما قدرت أفتح الملف (مو صوت ولا فيديو؟).")
    job["duration"] = round(duration, 1)
    kinds = {s.get("codec_type") for s in info.get("streams", [])}

    # ١) الكلام
    segments, language, heard_error, loud = [], None, "", None
    py = whisper_python()
    if "audio" in kinds and py:
        job["status"] = "listening"
        job["progress"] = 0
        wav = os.path.join(work, "audio.wav")
        subprocess.run([ffmpeg, "-y", "-v", "error", "-i", path, "-vn", "-ac", "1", "-ar", "16000", wav],
                       check=True, timeout=600)
        # كم الصوت عالي؟ عشان نفرّق بين «ساكت» و«فيه صوت وما طلع كلام»
        vd = subprocess.run([ffmpeg, "-v", "info", "-i", wav, "-af", "volumedetect", "-f", "null", "-"],
                            capture_output=True, text=True, timeout=300)
        m = re.search(r"mean_volume:\s*(-?[\d.]+) dB", vd.stderr or "")
        loud = float(m.group(1)) if m else None
        errlog = os.path.join(work, "whisper.err")
        errf = open(errlog, "w")
        proc = subprocess.Popen([py, "-u", "-c", WHISPER_SCRIPT, wav, WHISPER_MODEL],
                                stdout=subprocess.PIPE, stderr=errf, text=True)
        out = None
        deadline = time.time() + max(600, duration * 3)
        for line in proc.stdout:
            if line.startswith("@@JSON@@"):
                out = json.loads(line[8:])
                continue
            m = re.search(r"-->\s*(?:(\d+):)?(\d+):(\d+(?:\.\d+)?)\]", line)
            if m:
                job["progress"] = round(int(m.group(1) or 0) * 3600 + int(m.group(2)) * 60 + float(m.group(3)), 1)
            if time.time() > deadline:
                proc.kill()
                raise VideoError("سماع الفيديو طوّل مرة.")
        proc.wait(timeout=30)
        errf.close()
        if out:
            segments, language = out.get("segments", []), out.get("language")
            # Whisper أحياناً يطلّع جمل وهمية على الصمت («شكراً للمشاهدة»…)
            segments = [sg for sg in segments if sg["text"] and not re.fullmatch(r"[\s.…♪]*", sg["text"])]
        else:
            with open(errlog) as f:
                tail = [l.strip() for l in f.read().splitlines() if l.strip()][-1:]
            heard_error = (tail[0] if tail else "Whisper وقف بدون سبب")[:160]
            sys.stderr.write("whisper: %s\n" % heard_error)
        job["heard"] = bool(segments)
    job["language"] = language

    # ٢) اللقطات (لو عندك موديل يقرأ صور)
    scenes = ""
    vision = vision_model()
    if "video" in kinds and vision:
        job["status"] = "watching"
        n = 4 if duration <= 60 else 6
        images = []
        # لقطة من أول ثانيتين: العنوان المكتوب (زي عناوين الأخبار) غالباً يكون هنا
        times = [min(1.5, duration * 0.05)] + [duration * (i + 0.5) / n for i in range(n)]
        for i, t in enumerate(times):
            jpg = os.path.join(work, "f%d.jpg" % i)
            subprocess.run([ffmpeg, "-y", "-v", "error", "-ss", "%.2f" % t, "-i", path, "-frames:v", "1",
                            "-vf", "scale=640:-2", "-q:v", "4", jpg], timeout=120)
            if os.path.exists(jpg):
                with open(jpg, "rb") as f:
                    images.append(base64.b64encode(f.read()).decode())
        if images:
            prompt = ("هذي %d لقطات بالترتيب من فيديو مدته %s. صف باختصار وش يظهر في كل لقطة "
                      "(سطر لكل لقطة)، وانقل أي كتابة واضحة على الشاشة كما هي." % (len(images), fmt_clock(duration)))
            scenes = ollama_once(vision, prompt, images, timeout=600)
            job["frames"] = len(images)

    if not segments and not scenes:
        if heard_error:
            raise VideoError("ما قدرت أسمع الصوت: %s" % heard_error)
        if not py:
            raise VideoError("سماع الفيديو مو مركّب على الماك: شغّل mac-setup/whisper/install-whisper.sh")
        if "video" not in kinds:
            raise VideoError("ما لقيت كلام في المقطع.")
        raise VideoError("ما لقيت كلام في الفيديو، وما عندك موديل يقرأ الصور عشان أشوف اللقطات.")

    names = {"ar": "عربي", "en": "إنجليزي", "fr": "فرنسي", "tr": "تركي", "es": "إسباني", "de": "ألماني",
             "hi": "هندي", "ur": "أوردو", "fa": "فارسي", "ru": "روسي", "ja": "ياباني", "zh": "صيني", "ko": "كوري"}
    what = "فيديو" if "video" in kinds and job.get("frames") else ("مقطع صوتي" if "video" not in kinds else "فيديو")
    parts = ["%s مدته %s." % (what, fmt_clock(duration))]
    if segments:
        lines, size = [], 0
        for sg in segments:
            line = "[%s] %s" % (fmt_clock(sg["start"]), sg["text"])
            size += len(line)
            if size > 16000:
                lines.append("…(باقي الكلام انقطع لأنه طويل)")
                break
            lines.append(line)
        parts.append("الكلام في المقطع (%s):\n%s" % (names.get(language, language or "غير معروف"), "\n".join(lines)))
    elif heard_error:
        parts.append("ما قدرت أسمع صوت المقطع (خلل تقني: %s)، فلا تقول إنه ما فيه كلام." % heard_error)
    elif "audio" not in kinds:
        parts.append("المقطع ما فيه صوت أصلاً.")
    elif not py:
        parts.append("ما سمعت الصوت (سماع الفيديو مو مركّب على الماك)، فلا تقول إنه ما فيه كلام.")
    elif loud is not None and loud > -45:
        parts.append("فيه صوت في المقطع، بس ما طلع منه كلام واضح (غالباً موسيقى أو ضجيج أو كلام بعيد).")
    else:
        parts.append("ما فيه كلام مسموع في المقطع.")
    if scenes:
        parts.append("اللي يظهر في لقطات من الفيديو:\n" + scenes.strip())
    parts.append("ملاحظة للملخص: الفيديو جزء من نفس المحتوى (مثل التغريدة). لو النص المرفق يتكلم عن شي (رد فعل، تصريح، موقف) "
                 "فغالباً هو اللي في الفيديو: اربط بينهم، ولا تقول إن التغريدة ما وضحته وهو ظاهر في الفيديو.")
    return parts


_VISION = {"at": 0, "model": None}


def vision_model():
    """موديل محلي يقرأ صور (Ollama capabilities فيها vision). نحفظ الجواب ١٠ دقايق."""
    if time.time() - _VISION["at"] < 600:
        return _VISION["model"]
    base = load(CONFIG, {})["upstreams"]["ollama"].rstrip("/")
    found = None
    try:
        with urllib.request.urlopen(base + "/api/tags", timeout=10) as r:
            names = [m["name"] for m in json.loads(r.read()).get("models", [])]
        for name in names:
            if is_embed_model(name):
                continue
            body = json.dumps({"model": name}).encode()
            req = urllib.request.Request(base + "/api/show", data=body, headers={"Content-Type": "application/json"})
            with urllib.request.urlopen(req, timeout=10) as r:
                if "vision" in (json.loads(r.read()).get("capabilities") or []):
                    found = name
                    break
    except Exception:
        pass
    _VISION.update(at=time.time(), model=found)
    return found


def ollama_once(model, prompt, images=None, timeout=300, predict=-1):
    base = load(CONFIG, {})["upstreams"]["ollama"].rstrip("/")
    msg = {"role": "user", "content": prompt}
    if images:
        msg["images"] = images
    opts = {"num_ctx": 12288, "num_predict": predict, "temperature": 0}
    body = json.dumps({"model": model, "stream": False, "think": False, "messages": [msg],
                       "options": opts}).encode()
    req = urllib.request.Request(base + "/api/chat", data=body, headers={"Content-Type": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            text = json.loads(r.read()).get("message", {}).get("content", "")
    except urllib.error.HTTPError as e:
        if e.code != 400:
            raise
        # موديل ما يقبل think: نعيد بدونه
        body = json.dumps({"model": model, "stream": False, "messages": [msg], "options": opts}).encode()
        req = urllib.request.Request(base + "/api/chat", data=body, headers={"Content-Type": "application/json"})
        with urllib.request.urlopen(req, timeout=timeout) as r:
            text = json.loads(r.read()).get("message", {}).get("content", "")
    return re.sub(r"<think>.*?</think>", "", text, flags=re.S).strip()


def search_query(model, ask):
    """يحوّل نص المهمة لكلمات بحث قصيرة (الجملة الطويلة ما ترجّع نتائج)."""
    prompt = ("حوّل هذا الطلب لكلمات بحث قصيرة لمحرك بحث (٣ إلى ٨ كلمات). "
              "لو الموضوع منتجات أو أخبار تقنية أو أسماء إنجليزية اكتبها بالإنجليزي، وإلا بلغة الطلب. "
              "اكتب كلمات البحث بس، سطر واحد، بدون شرح ولا علامات تنصيص.\n\nالطلب: " + ask)
    try:
        body = json.dumps({"model": model, "stream": False, "think": False,
                           "messages": [{"role": "user", "content": prompt}],
                           "options": {"num_ctx": 2048, "temperature": 0}}).encode()
        base = load(CONFIG, {})["upstreams"]["ollama"].rstrip("/")
        r = urllib.request.urlopen(urllib.request.Request(base + "/api/chat", data=body,
                                                          headers={"Content-Type": "application/json"}), timeout=120)
        q = json.loads(r.read()).get("message", {}).get("content", "")
        q = re.sub(r"<think>.*?</think>", "", q, flags=re.S).strip().splitlines()
        q = re.sub(r"[\"'«»`*]", "", q[0] if q else "").strip()
        return q[:150] if 2 <= len(q) else ask
    except Exception:
        return ask


def _good_url(link):
    host = urllib.parse.urlsplit(link).hostname or ""
    return link.lower().startswith(("http://", "https://")) and "." in host


def clean_links(text, allowed):
    """يشيل الروابط اللي الموديل اخترعها أو الناقصة (مثل http://go/...)، ويخلي العنوان بس."""
    allowed = set(allowed)

    def md(m):
        title, link = m.group(1), m.group(2).strip()
        return m.group(0) if _good_url(link) and link in allowed else title
    text = re.sub(r"\[([^\]]+)\]\(([^)\s]+)\)", md, text)
    # روابط مكتوبة بدون صيغة: نشيل الغلط منها
    return re.sub(r"https?://[^\s)\]]+", lambda m: m.group(0) if _good_url(m.group(0)) and m.group(0) in allowed else "", text)


def run_task(uid, t):
    """ينفّذ مهمة: تذكير = إشعار بس، ai = بحث (لو لازم) + الموديل + إشعار. ويحفظ النتيجة."""
    u = find_user_by_id(uid)
    if not u:
        return None
    text, sources = "", []
    if t.get("kind") == "flight":
        return run_flight(uid, t)
    if t.get("kind") in ("email", "watch", "updates", "reboot", "disk", "backup") and (find_user_by_id(uid) or {}).get("role") != "owner":
        return {"text": ""}   # احتياط: ما تشتغل إلا للمالك
    if t.get("kind") == "email":
        return run_email(uid, t)
    runners = {"updates": run_updates, "reboot": run_reboot, "brief": run_brief, "weekly": run_weekly, "disk": run_disk, "backup": run_backup, "readlater": run_readlater}
    if t.get("kind") in runners:
        return runners[t["kind"]](uid, t)
    if t.get("kind") == "watch":
        return diagnose_test(uid, t)
    if t.get("kind") == "reminder":
        text = t.get("prompt") or t.get("title", "")
    else:
        model = pick_local_model(t.get("model") or u.get("last_model", ""))
        ctx = ""
        if t.get("search"):
            ask = t.get("prompt") or t.get("title", "")
            q = search_query(model, ask)
            sources = searx_results(q) if q else []
            if not sources and q != ask:
                sources = searx_results(ask)
            if sources:
                ctx = "\n\nنتائج بحث من النت (اليوم):\n" + "\n".join(
                    "%d. %s — %s\n%s" % (i + 1, s["title"], s["url"], s["content"]) for i, s in enumerate(sources))
        memory = "\n".join(i["text"] for i in mem_items(u) if i["cat"] in MEM_CORE)
        prompt = ("أنت مساعد شخصي. هذي مهمة مجدولة طلبها المستخدم، نفّذها الحين ورد بالنتيجة مباشرة، "
                  "مختصرة وواضحة، بنفس لغة الطلب ولهجته. اليوم %s.%s\n\nالمهمة: %s%s%s" % (
                      datetime.date.today().isoformat(),
                      ("\nعن المستخدم:\n" + memory) if memory else "", t.get("prompt") or t.get("title", ""), ctx,
                      ("\n\nمهم: أي شي تذكره من نتائج البحث حط رابطه جنبه بهذي الصيغة [العنوان](الرابط). "
                       "لا تقول «رقم ٣» أو «الروابط اللي فوق»، المستخدم ما يشوف النتائج. ولا تخترع رابط مو موجود فوق.")
                      if sources else "\n\nمهم: ما عندك نتائج بحث، فلا تكتب أي رابط أبد."))
        try:
            body = json.dumps({"model": model, "stream": False, "think": False,
                               "messages": [{"role": "user", "content": prompt}],
                               "options": {"num_ctx": 8192}}).encode()
            base = load(CONFIG, {})["upstreams"]["ollama"].rstrip("/")
            r = urllib.request.urlopen(urllib.request.Request(base + "/api/chat", data=body,
                                                              headers={"Content-Type": "application/json"}), timeout=600)
            text = json.loads(r.read()).get("message", {}).get("content", "").strip()
        except Exception as e:
            text = "ما قدرت أنفّذ المهمة: %s" % e
        text = re.sub(r"<think>.*?</think>", "", text, flags=re.S).strip()
        text = clean_links(text, [x["url"] for x in sources])
    run = {"at": int(time.time()), "text": text[:6000], "sources": [{"title": s["title"], "url": s["url"]} for s in sources]}
    path = _mem_file(uid, "task-" + re.sub(r"[^0-9a-f]", "", t["id"]))
    runs = load(path, [])
    runs.insert(0, run)
    save(path, runs[:30])

    def done(x):
        for task in x.get("tasks", []):
            if task["id"] == t["id"]:
                task["last_run"] = run["at"]
                task["last_text"] = text[:300]
                if task.get("repeat") == "once":
                    task["enabled"] = False
                task["next_run"] = int(task_next_run(task)) if task.get("enabled") else 0
    update_user(uid, done)
    body = re.sub(r"[#*_`>]", "", text).strip()
    send_push(uid, t.get("title") or "مهمة مجدولة", body[:180] + ("…" if len(body) > 180 else ""),
              {"open": "task", "task": t["id"]})
    return run


def task_worker():
    while True:
        time.sleep(30)
        now_ts = time.time()
        for u in load(USERS, {"users": []})["users"]:
            for t in u.get("tasks", []):
                if t.get("enabled") and 0 < t.get("next_run", 0) <= now_ts and t.get("running_since", 0) < now_ts - 900:
                    def mark(x, tid=t["id"]):
                        for task in x.get("tasks", []):
                            if task["id"] == tid:
                                task["running_since"] = int(time.time())
                                # الموعد الجاي على طول (عشان ما تنعاد لو تأخر التنفيذ)
                                task["next_run"] = (int(task_next_run(task, after=time.time() + 60))
                                                    if task.get("repeat") != "once" or task.get("kind") == "flight" else 0)
                    update_user(u["id"], mark)
                    threading.Thread(target=_run_task_safe, args=(u["id"], dict(t)), daemon=True).start()


# ── متابعة الرحلات (FlightAware AeroAPI) ──
FLIGHT_FIELDS = ("status", "cancelled", "diverted", "sched_out", "est_out", "act_out", "sched_in", "est_in", "act_in",
                 "gate_out", "term_out", "gate_in", "term_in", "baggage", "origin", "dest", "airline", "progress")


def flight_dep_ts(t):
    st = t.get("flight_state") or {}
    for k in ("act_out", "est_out", "sched_out"):
        if st.get(k):
            return iso_ts(st[k])
    try:  # ما نعرف الوقت للحين: نص يوم الرحلة
        return datetime.datetime.strptime(t.get("date", ""), "%Y-%m-%d").replace(hour=12).timestamp()
    except ValueError:
        return 0


def flight_arr_ts(t):
    st = t.get("flight_state") or {}
    for k in ("act_in", "est_in", "sched_in"):
        if st.get(k):
            return iso_ts(st[k])
    return flight_dep_ts(t) + 4 * 3600


def flight_done(t):
    st = t.get("flight_state") or {}
    return bool(st.get("act_in") or st.get("cancelled") or "Arrived" in str(st.get("status", "")))


def flight_next_check(t, after):
    """الفحص الجاي: قبل الرحلة بأيام كل 6 ساعات، آخر 3 ساعات وهي طايرة كل 10 دقايق، ويوقف بعد الهبوط."""
    if not t.get("flight") or flight_done(t):
        return 0
    dep, arr = flight_dep_ts(t), flight_arr_ts(t)
    if not dep or after > arr + 12 * 3600:
        return 0
    if after < dep - 3 * 3600:
        return min(after + 6 * 3600, dep - 3 * 3600)
    if after < arr + 3600:
        return after + 600
    return after + 1800


def iso_ts(v):
    try:
        return datetime.datetime.fromisoformat(str(v).replace("Z", "+00:00")).timestamp()
    except ValueError:
        return 0


def local_hm(v, tz):
    """«14:30» بتوقيت المطار نفسه."""
    if not v:
        return ""
    try:
        import zoneinfo
        d = datetime.datetime.fromisoformat(str(v).replace("Z", "+00:00"))
        return d.astimezone(zoneinfo.ZoneInfo(tz)).strftime("%H:%M") if tz else d.strftime("%H:%M")
    except Exception:
        return ""


class FlightError(Exception):
    pass


def aeroapi_flight(ident, date):
    """رحلة واحدة (رقمها + تاريخ الإقلاع بتوقيت المطار) من AeroAPI، أو None لو ما انجدولت للحين."""
    key = load(CONFIG, {}).get("aeroapi_key")
    if not key:
        raise FlightError("حط مفتاح FlightAware في الإعدادات ← البوابة.")
    day = datetime.datetime.strptime(date, "%Y-%m-%d")
    now = datetime.datetime.utcnow()
    start = max(day - datetime.timedelta(days=1), now - datetime.timedelta(days=9))
    end = min(day + datetime.timedelta(days=2), now + datetime.timedelta(days=2))
    if end <= start:
        return None
    q = urllib.parse.urlencode({"start": start.strftime("%Y-%m-%dT%H:%M:%SZ"), "end": end.strftime("%Y-%m-%dT%H:%M:%SZ"),
                                "ident_type": "designator"})
    req = urllib.request.Request("https://aeroapi.flightaware.com/aeroapi/flights/%s?%s" % (urllib.parse.quote(ident), q),
                                 headers={"x-apikey": key, "Accept": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=30) as r:
            flights = json.loads(r.read()).get("flights") or []
    except urllib.error.HTTPError as e:
        if e.code in (401, 403):
            raise FlightError("مفتاح FlightAware غلط أو منتهي.")
        if e.code == 404:
            return None
        raise FlightError("FlightAware رد بخطأ %d." % e.code)
    for f in flights:
        tz = (f.get("origin") or {}).get("timezone")
        when = f.get("scheduled_out") or f.get("scheduled_off")
        if not when:
            continue
        try:
            import zoneinfo
            d = datetime.datetime.fromisoformat(when.replace("Z", "+00:00"))
            local = d.astimezone(zoneinfo.ZoneInfo(tz)) if tz else d
        except Exception:
            local = datetime.datetime.fromisoformat(when.replace("Z", "+00:00"))
        if local.date().isoformat() == date:
            return f
    return None


def flight_state(f):
    o, d = f.get("origin") or {}, f.get("destination") or {}
    place = lambda a: {"code": a.get("code_iata") or a.get("code") or "", "city": a.get("city") or a.get("name") or "",
                       "tz": a.get("timezone") or ""}
    return {
        "status": f.get("status") or "", "cancelled": bool(f.get("cancelled")), "diverted": bool(f.get("diverted")),
        "sched_out": f.get("scheduled_out") or f.get("scheduled_off"), "est_out": f.get("estimated_out") or f.get("estimated_off"),
        "act_out": f.get("actual_out") or f.get("actual_off"),
        "sched_in": f.get("scheduled_in") or f.get("scheduled_on"), "est_in": f.get("estimated_in") or f.get("estimated_on"),
        "act_in": f.get("actual_in") or f.get("actual_on"),
        "gate_out": f.get("gate_origin") or "", "term_out": f.get("terminal_origin") or "",
        "gate_in": f.get("gate_destination") or "", "term_in": f.get("terminal_destination") or "",
        "baggage": f.get("baggage_claim") or "", "origin": place(o), "dest": place(d),
        "airline": f.get("operator_iata") or f.get("operator") or "", "progress": f.get("progress_percent") or 0,
        "delay": int((f.get("departure_delay") or 0) // 60),
    }


def flight_changes(old, new):
    """التغييرات اللي تستاهل إشعار (بالعربي)."""
    o_tz = new["origin"].get("tz")
    d_tz = new["dest"].get("tz")
    msgs = []
    if new["cancelled"] and not old.get("cancelled"):
        return ["انلغت الرحلة ❌"]
    if new["diverted"] and not old.get("diverted"):
        msgs.append("الرحلة تحوّلت لمطار ثاني ⚠️")
    if new.get("act_in") and not old.get("act_in"):
        msgs.append("وصلت %s الساعة %s%s" % (new["dest"]["city"] or new["dest"]["code"], local_hm(new["act_in"], d_tz),
                                            (" · السير %s" % new["baggage"]) if new.get("baggage") else ""))
        return msgs
    if new.get("act_out") and not old.get("act_out"):
        msgs.append("أقلعت الساعة %s · الوصول المتوقع %s" % (local_hm(new["act_out"], o_tz),
                                                           local_hm(new.get("est_in") or new.get("sched_in"), d_tz)))
    elif new.get("est_out") and old.get("est_out") != new["est_out"]:
        before = iso_ts(old.get("est_out") or old.get("sched_out") or new.get("sched_out"))
        after = iso_ts(new["est_out"])
        if before and abs(after - before) >= 10 * 60:
            late = int((after - iso_ts(new.get("sched_out"))) // 60) if new.get("sched_out") else 0
            msgs.append("الإقلاع صار %s بدل %s%s" % (local_hm(new["est_out"], o_tz), local_hm(new.get("sched_out"), o_tz),
                                                     (" (تأخير %d د)" % late) if late >= 5 else (" (تقدّم)" if late < 0 else "")))
    if new.get("gate_out") and old.get("gate_out") != new["gate_out"]:
        msgs.append(("البوابة تغيّرت من %s إلى %s" % (old["gate_out"], new["gate_out"])) if old.get("gate_out")
                    else "البوابة %s%s" % (new["gate_out"], (" · الصالة %s" % new["term_out"]) if new.get("term_out") else ""))
    return msgs


def run_flight(uid, t):
    ident, date = t.get("flight", ""), t.get("date", "")
    old = t.get("flight_state") or {}
    try:
        f = aeroapi_flight(ident, date)
        err = None
    except FlightError as e:
        f, err = None, str(e)
    except Exception as e:
        f, err = None, "ما قدرت أوصل FlightAware: %s" % e
    msgs, state = [], old
    first = not t.get("last_run")
    if f:
        state = flight_state(f)
        msgs = flight_changes(old, state) if old else []
        if first:
            o_tz = state["origin"]["tz"]
            msgs = ["بدأت أتابع %s %s ← %s · الإقلاع %s%s" % (
                ident, state["origin"]["code"], state["dest"]["code"],
                local_hm(state.get("est_out") or state.get("sched_out"), o_tz),
                (" (متأخرة %d د)" % state["delay"]) if state.get("delay", 0) >= 10 else " · في موعدها")
                + ((" · البوابة %s" % state["gate_out"]) if state.get("gate_out") else "")]
    elif first:
        msgs = [err or "الرحلة %s ما انجدولت في النظام للحين، بشيّك عليها لما يقرب موعدها." % ident]

    path = _mem_file(uid, "task-" + re.sub(r"[^0-9a-f]", "", t["id"]))
    runs = load(path, [])
    text = "\n".join(msgs)
    if text:
        runs.insert(0, {"at": int(time.time()), "text": text, "sources": []})
        save(path, runs[:60])

    def done(x):
        for task in x.get("tasks", []):
            if task["id"] == t["id"]:
                task["last_run"] = int(time.time())
                task["flight_state"] = state
                if err:
                    task["flight_error"] = err
                else:
                    task.pop("flight_error", None)
                if text:
                    task["last_text"] = text[:300]
                if flight_done(task):
                    task["enabled"] = False
                task["next_run"] = int(task_next_run(task)) if task.get("enabled") else 0
                task.pop("running_since", None)
    update_user(uid, done)
    if text and not (first and not f and not err):
        send_push(uid, "%s · %s" % (ident, state.get("dest", {}).get("city") or "رحلتك") if state else ident,
                  text[:180], {"open": "task", "task": t["id"]})
    return {"text": text}


# ── ملخص الإيميل (تطبيق Mail على الماك: Gmail وOutlook وiCloud وYahoo… بصلاحية قراءة بس) ──
MAIL_SCRIPT = r"""
on run argv
    set d to (current date) - ((item 1 of argv) as integer)
    set maxN to (item 2 of argv) as integer
    set out to ""
    -- Mail بطيء مع حسابات كثيرة: مهلة طويلة، وكل حساب لحاله (أسرع من الوارد الموحّد)
    with timeout of 900 seconds
        tell application "Mail"
            repeat with acc in accounts
                if enabled of acc then
                    set accName to name of acc
                    set mb to missing value
                    repeat with nm in {"INBOX", "Inbox", "inbox"}
                        try
                            set mb to mailbox (nm as text) of acc
                            exit repeat
                        end try
                    end repeat
                    if mb is not missing value then
                        set msgs to (messages of mb whose date received > d)
                        set n to count of msgs
                        if n > maxN then set n to maxN
                        repeat with i from 1 to n
                            set m to item i of msgs
                            set c to ""
                            try
                                set c to content of m
                            end try
                            if length of c > 2500 then set c to text 1 thru 2500 of c
                            set out to out & "@@MSG@@" & (message id of m) & "@@F@@" & (sender of m) & "@@F@@" & (subject of m) & "@@F@@" & ((date received of m) as «class isot» as string) & "@@F@@" & accName & "@@F@@" & (read status of m as string) & "@@F@@" & c
                        end repeat
                    end if
                end if
            end repeat
        end tell
    end timeout
    return out
end run
"""
EMAIL_CUES = re.compile(r"(إيميل|ايميل|الإيميل|الايميل|بريد|email|e-mail|mail|ردّ على|رد على|ارد على)", re.I)
EMAIL_MAX = 60   # لكل حساب

EMAIL_PROMPT = """صنّف إيميلات المستخدم الجديدة. اليوم {today}.
- reply: يحتاج رد أو تصرّف من المستخدم نفسه (شخص يسأله أو يطلب منه شي، موعد يحتاج تأكيد، طلب اعتماد). مو الإعلانات ولا الإشعارات الآلية.
- info: مهم يعرفه بس ما يحتاج رد (فواتير، مواعيد، شحنات، تنبيهات أمان، تحويلات، رحلات).
- ignore: إعلانات، نشرات، عروض، إشعارات تواصل اجتماعي، رسائل آلية ما تهم.
لكل إيميل في reply وinfo اكتب note: جملة قصيرة بالعامية السعودية وش المطلوب أو وش المهم (مع الأرقام والمواعيد لو فيه).

الإيميلات:
{emails}

رد بـ JSON بس:
{"reply": [{"i": 1, "note": "..."}], "info": [{"i": 2, "note": "..."}], "ignore": [3, 4]}"""


class MailError(Exception):
    pass


def mail_db_path():
    import glob
    c = sorted(glob.glob(os.path.expanduser("~/Library/Mail/V*/MailData/Envelope Index")),
               key=lambda p: int(re.search(r"/V(\d+)/", p).group(1)) if re.search(r"/V(\d+)/", p) else 0)
    return c[-1] if c else None


def mail_accounts():
    """معرّف الحساب ← اسمه/إيميله (من قاعدة حسابات النظام)."""
    import sqlite3
    out = {}
    for p in (os.path.expanduser("~/Library/Accounts/Accounts4.sqlite"),):
        try:
            con = sqlite3.connect("file:%s?mode=ro" % p, uri=True, timeout=5)
            for ident, desc, user in con.execute("SELECT ZIDENTIFIER, ZACCOUNTDESCRIPTION, ZUSERNAME FROM ZACCOUNT"):
                if ident:
                    out[ident.upper()] = " ".join(x for x in (desc, user) if x)
            con.close()
        except Exception:
            pass
    return out


def emlx_bodies(root, mailbox_urls, rowids):
    """نص الإيميلات من ملفات emlx (لما الملخص المحفوظ ناقص)."""
    import email
    from email import policy
    want, found = set(rowids), {}
    dirs = set()
    for url in mailbox_urls:
        m = re.match(r"^[a-z]+://([^/]+)/(.+)$", url or "")
        if not m:
            continue
        acc = urllib.parse.unquote(m.group(1))
        box = urllib.parse.unquote(m.group(2)).replace("/", ".mbox/") + ".mbox"
        dirs.add(os.path.join(root, acc, box))
    for d in dirs:
        for dp, _, files in os.walk(d):
            for f in files:
                if not f.endswith(".emlx"):
                    continue
                rid = f.split(".")[0]
                if not rid.isdigit() or int(rid) not in want:
                    continue
                try:
                    with open(os.path.join(dp, f), "rb") as fh:
                        n = int(fh.readline().strip() or 0)
                        msg = email.message_from_bytes(fh.read(n) if n else fh.read(), policy=policy.default)
                    part = msg.get_body(preferencelist=("plain", "html"))
                    txt = part.get_content() if part else ""
                    if part is not None and part.get_content_type() == "text/html":
                        txt = re.sub(r"(?is)<(script|style)[^>]*>.*?</\1>", " ", txt)
                        txt = htmllib.unescape(re.sub(r"<[^>]+>", " ", txt))
                    found[int(rid)] = re.sub(r"[ \t]+", " ", txt).strip()[:2500]
                except Exception:
                    pass
                want.discard(int(rid))
                if not want:
                    return found
    return found


TRACK_PARAM = re.compile(r"(?:track(?:ing)?[_-]?(?:num(?:ber)?s?|no|id)?|tracknumbers|awb|shipment(?:number|id)?|waybill|"
                         r"consignment|tid|trackingid|tracking-id|parcel|barcode)$", re.I)
TRACK_HOST = re.compile(r"(track|smsa|aramex|splonline|spl\.|naqel|dhl|fedex|ups\.com|imile|jtexpress|jt-express|aymakan|"
                        r"zajil|ajex|thabit|smsaexpress|saudipost|shipa|17track|parcel|logistic|shipment|delivery)", re.I)


def tracking_from_links(links):
    """رقم التتبع من روابط إيميل الشحن (مثل ?tracknumbers=123 أو /track/123). يرجع (رقم، رابط)."""
    for l in links:
        try:
            u = urllib.parse.urlsplit(l)
        except ValueError:
            continue
        if not TRACK_HOST.search(u.netloc + u.path):
            continue
        for k, vals in urllib.parse.parse_qs(u.query).items():
            if TRACK_PARAM.search(k):
                for v in vals:
                    v = v.split(",")[0].strip()
                    if re.fullmatch(r"[A-Za-z0-9\-]{6,40}", v) and re.search(r"\d{4}", v):
                        return v, l
        m = re.search(r"/(?:track(?:ing)?|shipment|awb|waybill)s?/([A-Za-z0-9\-]{6,40})(?:/|$)", u.path, re.I)
        if m and re.search(r"\d{4}", m.group(1)):
            return m.group(1), l
    return None, (links[0] if links else None)


CARRIER_AWB = re.compile(r"(?:smsa|aramex|naqel|spl|saudi ?post|aymakan|imile|j&t|jt ?express|dhl|fedex|ups|ajex|thabit|zajil|"
                         r"awb|tracking|waybill|شحنة|رقم التتبع|بوليصة)[^0-9A-Z]{0,40}([A-Z]{0,3}\d{9,22}[A-Z]{0,2})", re.I)


def resolve_track_link(link):
    """زر «Track Shipment» غالباً رابط تحويل (ضغطات الإيميل): نتبعه لين نوصل صفحة شركة الشحن ونطلّع رقم البوليصة.
    مواقع عامة بس، ونقرأ أول 200KB."""
    if not link or not public_url_ok(link):
        return None, link
    try:
        req = urllib.request.Request(link, headers={"User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 14_0) AppleWebKit/605.1.15 "
                                                                  "(KHTML, like Gecko) Version/17.0 Safari/605.1.15"})
        with _PUBLIC_OPENER.open(req, timeout=20) as r:
            final = r.geturl()
            body = r.read(200_000).decode("utf-8", "replace")
    except Exception as e:
        sys.stderr.write("track link: %s\n" % e)
        return None, link
    num, _ = tracking_from_links([final])
    if num:
        return num, final
    m = CARRIER_AWB.search(re.sub(r"<[^>]+>", " ", body))
    return (m.group(1) if m else None), final


def ship_status(s):
    """حالة الشحنة بكلمات ثابتة (الحالة الحية والتنبيهات تعتمد عليها)."""
    t = (s or "").strip().lower()
    if not t:
        return ""
    if re.search(r"(out for delivery|خرج|مع المندوب|للمندوب|في الطريق إليك|قيد التوصيل|on (its|the) way to you|with (the )?courier|"
                 r"سيتم (ال)?(توصيل|تسليم)|will be delivered today|delivering today|اليوم بين)", t):
        return "خرجت للتوصيل"
    if re.search(r"(delivered|وصل|(?<!ي)تم (ال)?(توصيل|تسليم)|استلمت|تم استلام)", t):
        return "وصلت"
    if re.search(r"(pick ?up|جاهزة للاستلام|available for)", t):
        return "جاهزة للاستلام"
    if re.search(r"(delay|تأخ|exception|مشكلة|failed|ما قدروا)", t):
        return "تأخرت"
    if re.search(r"(transit|في الطريق|on the way|customs|جمارك|arrived at)", t):
        return "في الطريق"
    if re.search(r"(shipped|انشحن|dispatched|شُحن|تم الشحن)", t):
        return "انشحنت"
    return s.strip()[:40]


# ── رسايل شركات الشحن (من الجوال): تحدّث الشحنة والحالة الحية على طول ──
CARRIERS = [("سمسا", r"smsa|سمسا"), ("أرامكس", r"aramex|[اأ]رامكس"), ("البريد السعودي", r"\bspl\b|saudi ?post|سبل|البريد السعودي"),
            ("ناقل", r"naqel|ناقل"), ("أي مكان", r"aymakan|[اأ]ي ?مكان"), ("iMile", r"imile|[اآ]ي ?مايل"),
            ("J&T", r"j&t|j ?& ?t express|jt ?express|جي ?[اآ]ند ?تي"), ("DHL", r"\bdhl\b"), ("زاجل", r"zajil|زاجل"),
            ("ثابت", r"thabit|ثابت"), ("Ajex", r"ajex"), ("UPS", r"\bups\b"), ("FedEx", r"fedex"), ("Redbox", r"redbox"),
            ("Flow", r"\bflow\b"), ("Shipa", r"shipa")]
SHIP_CUE = re.compile(r"(شحن|الشحنة|شحنتك|طرد|طلبك|المندوب|بوليصة|shipment|parcel|package|courier|awb|waybill|tracking|delivery)", re.I)


def ship_carrier(sender, text):
    for name, pat in CARRIERS:
        if re.search(pat, sender or "", re.I) or re.search(pat, (text or "")[:400], re.I):
            return name
    return ""


def ship_like(text, sender=""):
    """رسالة شركة شحن؟ (مو رسالة بنك ولا رمز تحقق لحاله)"""
    if ship_carrier(sender, text) or (SHIP_CUE.search(text or "") and ship_awb(text)):
        return True
    # «سيتم تسليم شحنتك اليوم» بدون رقم: بس لو الكلمة شحنة/طرد (مو «طلبك» من تطبيقات الأكل)
    return bool(re.search(r"(شحن|طرد|shipment|parcel|package)", text or "", re.I)
                and ship_status(text) in ("خرجت للتوصيل", "وصلت"))


def ship_awb(text):
    """رقم البوليصة من نص الرسالة (مو رقم جوال ولا رمز تحقق)."""
    num, _ = tracking_from_links(re.findall(r"https?://\S+", text or ""))
    if num:
        return num.upper()
    best = ""
    for m in re.finditer(r"(?<![\w])([A-Z]{0,3}\d{8,22}[A-Z]{0,2})(?![\w])", text or "", re.I):
        n = m.group(1).upper()
        digits = re.sub(r"\D", "", n)
        if re.fullmatch(r"(0?5\d{8}|9665\d{8}|966\d{8,9}|800\d{7}|9200\d{5}|920\d{6})", digits):
            continue   # أرقام جوالات وخدمة عملاء
        if len(n) > len(best):
            best = n
    return best


def _ship_vendor(x):
    v = re.sub(r"\.(com|sa|ae|net)$", "", (x.get("vendor") or "").strip().lower())
    return re.sub(r"\s+", " ", v)


def ships_public(ships, now=None):
    """قائمة الشحنات في التطبيق. الملف نفسه ما يتغير، بس ما نعرض:
    - اللي وصلت من أكثر من ٣ أيام (أو وصلت وما نعرف متى، وعمرها أكثر من ٣ أيام)
    - اللي ما لها حالة وعمرها أكثر من ٣ أيام
    - «تم الطلب» لو نفس المتجر عنده شحنة مع شركة شحن (هي نفسها)
    «updated» يتجدد كل ما انقرى الإيميل، فالعمر نحسبه من أول مرة شفناها."""
    now = now or int(time.time())
    def born(x):
        return int(_num(x.get("msg_at")) or _num(x.get("created")) or _num(x.get("updated")) or 0)
    def when(x):
        return int(_num(x.get("updated")) or born(x))
    out = []
    for x in ships:
        if x.get("hidden"):
            continue   # شلتها بنفسك
        st = ship_status(x.get("status", ""))
        # ما جانا «وصلت» بس واضح إنها وصلت: «خرجت للتوصيل» وما جت أي رسالة عنها من ٤ أيام
        # (بعض الشحنات تبقى «خارجة للتوصيل» كم يوم وتجي رسالة كل يوم: كل رسالة تبدأ العدّ من جديد)،
        # أو ماشية بدون أي تحديث من ٨ أيام
        if not x.get("delivered") and st != "وصلت" and (
                (st == "خرجت للتوصيل" and now - when(x) > 4 * 86400)
                or (st and now - when(x) > 8 * 86400) or (not st and x.get("carrier") and now - born(x) > 5 * 86400)):
            continue
        if x.get("delivered") or st == "وصلت":
            # (النسخ القديمة كانت تجدد وقت الوصول كل ما انقرى الإيميل، فنشوف عمر الشحنة بعد)
            if now - (int(_num(x.get("delivered")) or 0) or born(x)) > 3 * 86400 or now - born(x) > 7 * 86400:
                continue
        elif not st and now - born(x) > 3 * 86400:
            continue
        out.append(x)
    moving = {_ship_vendor(x) for x in out if _ship_vendor(x) and x.get("carrier")
              and ship_status(x.get("status", "")) not in ("", "تم الطلب")}
    out = [x for x in out if not (_ship_vendor(x) in moving and not x.get("carrier")
                                  and ship_status(x.get("status", "")) in ("", "تم الطلب"))]
    # التكرار: نفس المتجر وصلت له شحنة، فالقديمة اللي «خرجت للتوصيل» أو بدون حالة من نفس المتجر هي نفسها
    def done_at(x):
        if x.get("delivered") or ship_status(x.get("status", "")) == "وصلت":
            return int(_num(x.get("delivered")) or when(x))
        return 0
    last_done = {}
    for x in out:
        v, d = _ship_vendor(x), done_at(x)
        if v and d:
            last_done[v] = max(last_done.get(v, 0), d)
    def twin(x):
        v = _ship_vendor(x)
        # نفسها بس لو ما جا عنها شي بعد ما وصلت الثانية (لو جت لها رسالة بعدها، هي طلب ثاني ونخليها)
        return (v in last_done and not done_at(x) and when(x) <= last_done[v]
                and ship_status(x.get("status", "")) in ("", "تم الطلب", "خرجت للتوصيل"))
    out = [x for x in out if not twin(x)]
    # وصلت مرتين لنفس المتجر بنفس اليومين (إيميل + رسالة): نخلي وحدة
    seen, uniq = [], []
    for x in sorted(out, key=lambda x: -done_at(x)):
        d, v = done_at(x), _ship_vendor(x)
        if d and v and any(v == sv and abs(d - sd) < 2 * 86400 for sv, sd in seen):
            continue
        if d and v:
            seen.append((v, d))
        uniq.append(x)
    out = uniq
    # الماشية فوق (الأحدث أول)، واللي وصلت تحت
    out.sort(key=lambda x: (bool(x.get("delivered") or ship_status(x.get("status", "")) == "وصلت"), -when(x)))
    return out


def ship_close_twin(ships, rec, now):
    """وصلت شحنة من متجر، والرسالة جت برقم ثاني (رقم الطلب بدل رقم التتبع): لو فيه شحنة وحدة بس من نفس المتجر
    «خرجت للتوصيل»، هي نفسها، نقفلها عشان الحالة الحية تنشال. لو فيه أكثر من وحدة ما نخمّن."""
    v = (rec.get("vendor") or "").strip().lower()
    if not v:
        return
    twins = [x for x in ships if x is not rec and not x.get("delivered")
             and (x.get("vendor") or "").strip().lower() == v
             and ship_status(x.get("status", "")) == "خرجت للتوصيل" and now - x.get("updated", 0) < 2 * 86400]
    if len(twins) == 1:
        twins[0].update(status="وصلت", delivered=now, updated=now)


def ship_sms(uid, items):
    """items: [{"text","sender","at"}] من الجوال. يرجع الجديد (للتنبيه)."""
    path = _mem_file(uid, "shipments")
    ships = load(path, [])
    now = int(time.time())
    news, changed, new_num = [], False, False
    # تنظيف مرة وحدة: شحنات انسوت من رسايل قديمة (قبل ما نشيّك على تاريخ الرسالة)
    if any(x.get("source") == "sms" and "msg_at" not in x for x in ships):
        ships = [x for x in ships if not (x.get("source") == "sms" and "msg_at" not in x)]
        changed = True
    # الأقدم أول عشان آخر حالة هي اللي تبقى
    items = sorted(items, key=lambda it: _num(it.get("at")) if isinstance(it, dict) else 0)
    for it in items:
        # رسالة شحن قديمة (أكثر من ١٤ يوم): الشحنة خلصت، ما نسوي منها شحنة ولا تنبيه
        at = int(_num(it.get("at")) or now)
        if now - at > 14 * 86400:
            continue
        text = str(it.get("text") or "")[:1500]
        sender = str(it.get("sender") or "")[:40]
        if not ship_like(text, sender):
            continue
        carrier = ship_carrier(sender, text)
        num = ship_awb(text)
        status = ship_status(text) if re.search(r"(خرج|المندوب|توصيل|تسليم|استلام|وصل|deliver|transit|في الطريق|shipped|انشحن|"
                                                r"pick ?up|جاهزة|تأخ|delay|جمارك|customs)", text, re.I) else ""
        vendor = ""
        m = re.search(r"(?:from|من (?:متجر )?)\s*([A-Za-z][\w&.\-]{2,24})", text, re.I)
        if m and not re.search(r"\d", m.group(1)):
            vendor = m.group(1)
        rec = next((x for x in ships if num and x.get("tracking") == num), None)
        if rec is None:
            # شحنة من الإيميل بدون رقم (مثل iHerb): نربطها بأحدث شحنة ما وصلت من نفس الشركة أو بدون شركة
            open_ = [x for x in ships if not x.get("delivered") and now - x.get("updated", 0) < 14 * 86400
                     and not t17_plausible(x.get("tracking", ""), True)
                     and (not x.get("carrier") or not carrier or carrier in x["carrier"] or x["carrier"] in carrier
                          or ship_carrier(x.get("carrier", ""), "") == carrier)]
            if open_:
                rec = max(open_, key=lambda x: x.get("updated", 0))
        if rec is None:
            if not num:
                continue
            rec = {"key": _key("ship", num), "vendor": vendor, "carrier": carrier, "tracking": num, "status": "",
                   "created": now, "updated": now, "source": "sms", "msg_at": at}
            ships.append(rec)
            changed = True
        if num and not t17_plausible(rec.get("tracking", ""), True):
            rec["tracking"] = num
            new_num = True
            changed = True
        if carrier and not rec.get("carrier"):
            rec["carrier"] = carrier
        if vendor and not rec.get("vendor"):
            rec["vendor"] = vendor
        if status and status != rec.get("status"):
            rec["status"] = status
            rec["event"] = re.sub(r"\s+", " ", text)[:120]
            news.append("📦 شحنة %s: %s" % (rec.get("vendor") or rec.get("carrier") or "", status))
        if status == "وصلت":
            rec.setdefault("delivered", now)
            ship_close_twin(ships, rec, now)
        rec["updated"] = now
        rec["sms_at"] = now
        rec["msg_at"] = max(at, rec.get("msg_at", 0))
        changed = True
    if changed:
        save(path, ships[-40:])
    if new_num and load(CONFIG, {}).get("track17_key"):
        threading.Thread(target=t17_tick, args=(uid,), daemon=True).start()
    if news:
        send_push(uid, "الشحنات", " · ".join(news)[:180], {"open": "bookings"})
        u = find_user_by_id(uid)
        if u:
            threading.Thread(target=live_tick, args=(u,), daemon=True).start()   # الحالة الحية على طول
    return news


def emlx_links(root, mbox, rowid):
    """الروابط (href) من ملف الإيميل نفسه: الملخص المحفوظ في Mail ما فيه روابط."""
    m = re.match(r"^[a-z]+://([^/]+)/(.+)$", mbox or "")
    if not m or not root:
        return []
    d = os.path.join(root, urllib.parse.unquote(m.group(1)), urllib.parse.unquote(m.group(2)).replace("/", ".mbox/") + ".mbox")
    for dp, _, files in os.walk(d):
        for f in files:
            if f.split(".")[0] == str(rowid) and f.endswith(".emlx"):
                try:
                    with open(os.path.join(dp, f), "rb") as fh:
                        raw = fh.read(3_000_000).decode("utf-8", "replace")
                except OSError:
                    return []
                raw = re.sub(r"=\r?\n", "", raw).replace("=3D", "=")   # quoted-printable
                links = re.findall(r'href=["\']?(https?://[^"\'\s>]+)', raw, re.I) or re.findall(r"https?://[^\s\"'<>)]+", raw)
                out = []
                for l in links:
                    l = htmllib.unescape(l)
                    if l not in out and TRACK_HOST.search(l):
                        out.append(l)
                return out[:20]
    return []


def mail_fetch_db(since_sec, senders=None, limit=300):
    """يقرأ قاعدة بيانات Mail مباشرة (سريع، قراءة بس). يحتاج «الوصول الكامل للقرص» لبايثون البوابة.
    senders: لو موجودة، الإيميلات اللي عنوان مرسلها فيه وحدة منها بس (للمصروف)، وبدون حد لكل حساب."""
    import sqlite3
    import tempfile
    src = mail_db_path()
    if not src:
        return None
    tmp = tempfile.mkdtemp(prefix="mail-", dir=HOME)
    try:
        try:
            for ext in ("", "-wal", "-shm"):
                if os.path.exists(src + ext):
                    shutil.copy2(src + ext, os.path.join(tmp, "idx" + ext))
        except PermissionError:
            raise MailError("البوابة تحتاج «الوصول الكامل للقرص» عشان تقرأ الإيميل بسرعة: على الماك ميني افتح إعدادات النظام ← "
                            "الخصوصية والأمان ← الوصول الكامل للقرص، اضغط + وأضف هذا الملف (Cmd+Shift+G والصق المسار):\n%s\n"
                            "وبعدين أعد تشغيل البوابة." % os.path.realpath(sys.executable))
        con = sqlite3.connect(os.path.join(tmp, "idx"), timeout=10)
        cols = {r[1] for r in con.execute("PRAGMA table_info(messages)")}
        has_summary = "summary" in cols
        has_global = "global_message_id" in cols
        q = ("SELECT m.ROWID, a.address, a.comment, %s s.subject, m.date_received, mb.url, m.read, %s, %s "
             "FROM messages m LEFT JOIN addresses a ON a.ROWID = m.sender LEFT JOIN subjects s ON s.ROWID = m.subject "
             "JOIN mailboxes mb ON mb.ROWID = m.mailbox %s %s "
             "WHERE m.date_received > ? AND m.deleted = 0 AND (mb.url LIKE '%%/INBOX' OR mb.url LIKE '%%/Inbox') %s "
             "ORDER BY m.date_received DESC LIMIT %d") % (
            "m.subject_prefix," if "subject_prefix" in cols else "'',",
            "su.summary" if has_summary else "''",
            "g.message_id_header" if has_global else "''",
            "LEFT JOIN summaries su ON su.ROWID = m.summary" if has_summary else "",
            "LEFT JOIN message_global_data g ON g.ROWID = m.global_message_id" if has_global else "",
            ("AND (%s)" % " OR ".join(["a.address LIKE ?"] * len(senders))) if senders else "",
            int(limit))
        rows = con.execute(q, (int(time.time() - since_sec),) + tuple("%%%s%%" % x for x in (senders or []))).fetchall()
        con.close()
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    accounts = mail_accounts()
    root = os.path.dirname(os.path.dirname(src))
    need = [r for r in rows if not (r[8] or "").strip()]
    bodies = emlx_bodies(root, {r[6] for r in need}, [r[0] for r in need]) if need else {}
    out, per = [], {}
    for rid, addr, name, prefix, subj, at, url, read, summ, mid in rows:
        acc_id = urllib.parse.unquote((re.match(r"^[a-z]+://([^/]+)/", url or "") or [None, ""])[1]).upper()
        acc = accounts.get(acc_id, "") or acc_id
        per[acc] = per.get(acc, 0) + 1
        if per[acc] > EMAIL_MAX and not senders:
            continue
        sender = ("%s <%s>" % (name, addr)) if name else (addr or "")
        body = (summ or "").strip() or bodies.get(rid, "")
        out.append({"id": (mid or str(rid))[:200], "from": sender, "name": (name or addr or "").strip('" '),
                    "subject": ((prefix or "") + (subj or "")).strip()[:200],
                    "at": datetime.datetime.fromtimestamp(at or 0).isoformat(timespec="seconds"),
                    "account": acc, "read": bool(read), "body": re.sub(r"\n{3,}", "\n\n", body)[:2500],
                    "rid": rid, "mbox": url or "", "mroot": root})
    return out


def mail_fetch(since_sec):
    """الإيميلات الجديدة من صندوق الوارد (قراءة بس): من قاعدة Mail مباشرة، ولو ما توفرت فمن AppleScript."""
    try:
        r = mail_fetch_db(since_sec)
        if r is not None:
            return r
    except MailError:
        raise
    except Exception as e:
        print("mail db: %s" % e, file=sys.stderr, flush=True)
    try:
        r = subprocess.run(["osascript", "-e", MAIL_SCRIPT, str(int(since_sec)), str(EMAIL_MAX)],
                           capture_output=True, text=True, timeout=960)
    except FileNotFoundError:
        raise MailError("قراءة الإيميل تشتغل على الماك بس.")
    except subprocess.TimeoutExpired:
        raise MailError("تطبيق Mail طوّل مرة. تأكد إنه شغّال ومحدّث.")
    if r.returncode != 0:
        err = (r.stderr or "").strip()
        if "-1743" in err or "Not authorized" in err:
            raise MailError("البوابة تحتاج إذن تتحكم في Mail: على الماك ميني افتح إعدادات النظام ← الخصوصية والأمان ← "
                            "الأتمتة (Automation)، وفعّل Mail تحت python3.")
        if "-1712" in err:
            raise MailError("تطبيق Mail طوّل مرة في الرد. افتحه على الماك ميني وخلّه يخلص مزامنة الحسابات، وبعدين جرّب مرة ثانية.")
        if "-600" in err or "isn’t running" in err or "not running" in err:
            raise MailError("تطبيق Mail مو شغّال على الماك ميني.")
        raise MailError("ما قدرت أقرأ من Mail: %s" % err[:160])
    out = []
    for block in r.stdout.split("@@MSG@@")[1:]:
        f = block.split("@@F@@")
        if len(f) < 7:
            continue
        sender = f[1].strip()
        out.append({"id": f[0].strip()[:200], "from": sender, "name": re.sub(r"\s*<.*?>\s*", "", sender).strip('" ') or sender,
                    "subject": f[2].strip()[:200], "at": f[3].strip(), "account": f[4].strip(), "read": f[5].strip() == "true",
                    "body": re.sub(r"\n{3,}", "\n\n", "@@F@@".join(f[6:])).strip()[:2500]})
    out.sort(key=lambda e: e["at"], reverse=True)
    return out


def account_label(acc):
    a = (acc or "").lower()
    for k, v in (("gmail", "Gmail"), ("google", "Gmail"), ("icloud", "iCloud"), ("outlook", "Outlook"), ("live", "Outlook"),
                 ("hotmail", "Outlook"), ("exchange", "Outlook"), ("yahoo", "Yahoo")):
        if k in a:
            return v
    return acc or ""


MAIL_MARK_SCRIPT = r"""
on run argv
    set d to (current date) - ((item 1 of argv) as integer)
    set ids to paragraphs of (item 2 of argv)
    set n to 0
    with timeout of 1500 seconds
        tell application "Mail"
            repeat with acc in accounts
                if enabled of acc then
                    set mb to missing value
                    repeat with nm in {"INBOX", "Inbox", "inbox"}
                        try
                            set mb to mailbox (nm as text) of acc
                            exit repeat
                        end try
                    end repeat
                    if mb is not missing value then
                        set msgs to (messages of mb whose read status is false and date received > d)
                        repeat with m in msgs
                            try
                                if ids contains (message id of m) then
                                    set read status of m to true
                                    set n to n + 1
                                end if
                            end try
                        end repeat
                    end if
                end if
            end repeat
        end tell
    end timeout
    return n
end run
"""


def mail_mark_read(uid, since_sec, ids):
    """يعلّم إيميلات محددة كمقروءة في Mail (بالخلفية). ما يحذف ولا ينقل ولا يرسل."""
    ids = [i.strip().strip("<>") for i in ids if i and "@" in i]
    if not ids:
        return

    def work():
        res = {"at": int(time.time()), "asked": len(ids)}
        try:
            r = subprocess.run(["osascript", "-e", MAIL_MARK_SCRIPT, str(int(since_sec)), "\n".join(ids)],
                               capture_output=True, text=True, timeout=1600)
            if r.returncode == 0:
                res["marked"] = int((r.stdout or "0").strip() or 0)
            else:
                err = (r.stderr or "").strip()
                res["error"] = ("البوابة تحتاج إذن تتحكم في Mail (الأتمتة)." if "-1743" in err
                                else "Mail طوّل في الرد." if "-1712" in err else err[:160])
        except Exception as e:
            res["error"] = str(e)[:160]
        save(_mem_file(uid, "email-marked"), res)
        if res.get("error"):
            print("mail mark: %s" % res["error"], file=sys.stderr, flush=True)

    threading.Thread(target=work, daemon=True).start()


# ── نتيجة مرتبة للتطبيق: سطر ملخص (head) وكروت (cards) بدل النص الطويل ──
_ALERT_SENDER = re.compile(r"uptime|kuma|monitor|alert|nagios|zabbix|grafana|statuscake|pingdom", re.I)
_ALERT_NOTE = re.compile(r"طافي|طايح|واقف|ما يرد|down|offline|ريستارت|انقطع", re.I)
_URGENT = re.compile(r"ادفع|تدفع|الدفع|سداد|تسدد|موعد|قبل |ينتهي|تنتهي|آخر يوم|عاجل|معلّق|معلق|يروح عليك|يلغى|ينلغي", re.I)


def pretty_sender(e):
    """اسم المرسل الواضح: الاسم لو فيه، وإلا اسم الموقع من الإيميل (no-reply@bitwarden.space ← Bitwarden)."""
    name = (e.get("name") or "").strip()
    if name and "@" not in name:
        return name[:40]
    addr = re.search(r"[\w.+-]+@([\w-]+(?:\.[\w-]+)+)", (e.get("from") or "") + " " + name)
    if not addr:
        return (name or "؟")[:40]
    parts = addr.group(1).lower().split(".")
    core = parts[-2] if len(parts) >= 2 else parts[0]
    if core in ("co", "com", "net", "org", "gov", "edu") and len(parts) >= 3:
        core = parts[-3]
    return core.capitalize()[:40]


def email_cards(reply, info, to_mark, marking, mode):
    alerts = [e for e in reply if _ALERT_SENDER.search(e.get("from", "") + " " + e.get("name", "")) and _ALERT_NOTE.search(e.get("note", "") + " " + e.get("subject", ""))]
    act = [e for e in reply if e not in alerts]
    act.sort(key=lambda e: 0 if _URGENT.search(e.get("note", "")) else 1)
    cards = [{"type": "email", "title": pretty_sender(e), "sub": e.get("note") or e.get("subject", ""),
              "account": account_label(e.get("account")), "urgent": bool(_URGENT.search(e.get("note", ""))),
              "reply_to": pretty_sender(e), "section": "act"} for e in act]
    if alerts:
        cards.append({"type": "alerts", "title": "تنبيهات المراقبة · %d" % len(alerts),
                      "sub": "، ".join(e.get("note") or e.get("subject", "") for e in alerts)[:200], "section": "alerts"})
    if marking:
        n_info = sum(1 for e in to_mark if e["id"] in {x["id"] for x in info})
        cards.append({"type": "read", "title": "خليتها مقروءة · %d" % len(to_mark),
                      "sub": "%d للعلم، و%d إعلانات" % (n_info, len(to_mark) - n_info) if mode != "all" or not reply
                      else "ومنها اللي تحتاج رد", "section": "read"})
    parts = []
    if act:
        parts.append("%d تحتاج منك شي" % len(act))
    if alerts:
        parts.append("%d تنبيهات سيرفرات" % len(alerts))
    head = {"level": "warn" if (act or alerts) else "ok",
            "text": "، و".join(parts) if parts else "ما فيه شي يحتاج منك شي"}
    return head, cards


def run_email(uid, t):
    u = find_user_by_id(uid)
    if not u:
        return None
    since = time.time() - (t.get("last_run") or (time.time() - 24 * 3600))
    since = min(max(since, 3600), 7 * 24 * 3600)
    try:
        emails = mail_fetch(since + 300)
        err = None
    except MailError as e:
        emails, err = [], str(e)
    reply, info, ignored = [], [], 0
    if emails:
        model = pick_local_model(t.get("model") or u.get("last_model", ""))
        listing = "\n\n".join("%d. من: %s\nالعنوان: %s\n%s" % (i + 1, e["from"], e["subject"], e["body"][:500])
                              for i, e in enumerate(emails))
        try:
            out = ask_json(model, EMAIL_PROMPT.replace("{today}", datetime.date.today().isoformat())
                           .replace("{emails}", listing[:24000]), timeout=900)
        except Exception as e:
            out, err = {}, "ما قدرت أصنّف الإيميلات: %s" % e
        seen = set()
        for key, bucket in (("reply", reply), ("info", info)):
            for x in out.get(key) or []:
                try:
                    i = int(x.get("i")) - 1
                except (TypeError, ValueError):
                    continue
                if 0 <= i < len(emails) and i not in seen:
                    seen.add(i)
                    bucket.append(dict(emails[i], note=_norm(x.get("note", ""))[:200]))
        ignored = len(emails) - len(seen)
    extra_lines, extra_items = ([], [])
    if emails:
        try:
            extra_lines, extra_items, _ = email_extras(uid, t, emails, model)
        except Exception as e:
            sys.stderr.write("email extras: %s\n" % e)

    mode = t.get("mark_read", "except_reply")
    reply_ids = {e["id"] for e in reply}
    to_mark = [e for e in emails if not e["read"] and (mode == "all" or (mode == "except_reply" and e["id"] not in reply_ids))]
    marking = not err and mode != "none" and bool(to_mark)
    lines = []
    last_mark = load(_mem_file(uid, "email-marked"), {})
    if last_mark.get("error") and last_mark.get("at", 0) > (t.get("last_run") or 0) - 60:
        lines.append("⚠️ المرة اللي فاتت ما قدرت أعلّم الإيميلات كمقروءة: %s" % last_mark["error"])
    if err:
        lines.append("⚠️ " + err)
    elif not emails:
        lines.append("ما وصلك إيميل جديد.")
    elif mode == "none":
        lines.append("**%d إيميل جديد**" % len(emails))
        if reply:
            lines.append("\n**يحتاج رد منك (%d)**" % len(reply))
            lines += ["- **%s**: %s · _%s_" % (e["name"], e["note"] or e["subject"], account_label(e["account"])) for e in reply]
        if info:
            lines.append("\n**مهم للعلم (%d)**" % len(info))
            lines += ["- %s: %s" % (e["name"], e["note"] or e["subject"]) for e in info]
        lines.append("\nتجاهلت %d (إعلانات ونشرات)." % ignored)
    else:
        # المختصر: اللي يحتاج رد بس، والباقي عدد
        if reply:
            lines.append("**يحتاج رد منك (%d)**" % len(reply))
            lines += ["- **%s** · _%s_: %s" % (e["name"], account_label(e["account"]), e["note"] or e["subject"]) for e in reply]
        else:
            lines.append("ما فيه شي يحتاج رد منك.")
        if marking:
            lines.append("\n✓ بتصير مقروءة: %d إيميل (%d للعلم و%d إعلان)" % (
                len(to_mark), sum(1 for e in to_mark if e["id"] in {x["id"] for x in info}),
                sum(1 for e in to_mark if e["id"] not in {x["id"] for x in info} and e["id"] not in reply_ids)))
            if mode == "all" and reply:
                lines[-1] = "\n✓ بتصير مقروءة: %d إيميل، ومنها اللي تحتاج رد" % len(to_mark)
    if extra_lines:
        lines.append("\n**الحجوزات والفواتير والشحنات**")
        lines += extra_lines
    if reply and not err:
        lines.append("\nتقدر تقول في المحادثة: «اكتب رد لإيميل %s»." % reply[0]["name"])
    if marking:
        mail_mark_read(uid, since + 300, [e["id"] for e in to_mark])
    text = "\n".join(lines)
    run = {"at": int(time.time()), "text": text, "sources": [], "items": extra_items}
    if not err and emails:
        run["head"], run["cards"] = email_cards(reply, info, to_mark, marking, mode)
        if extra_lines:
            run["more"] = "\n".join(extra_lines)
    elif not err:
        run["head"] = {"level": "ok", "text": "ما وصلك إيميل جديد"}
        run["cards"] = []
    path = _mem_file(uid, "task-" + re.sub(r"[^0-9a-f]", "", t["id"]))
    runs = load(path, [])
    runs.insert(0, run)
    save(path, runs[:30])
    if reply or info:
        # آخر الإيميلات المهمة (عشان «اكتب رد…» في المحادثة)
        save(_mem_file(uid, "email-last"), {"at": run["at"], "reply": reply, "info": info})

    def done(x):
        for task in x.get("tasks", []):
            if task["id"] == t["id"]:
                task["last_run"] = run["at"]
                task["last_text"] = re.sub(r"[*_]", "", text)[:300]
                if task.get("repeat") == "once":
                    task["enabled"] = False
                task["next_run"] = int(task_next_run(task)) if task.get("enabled") else 0
                task.pop("running_since", None)
    update_user(uid, done)
    if err:
        body = err
    elif reply:
        body = "يحتاج رد (%d): %s" % (len(reply), "، ".join(e["name"] for e in reply[:3]))
        if info:
            body += " · مهم: %d" % len(info)
    elif info:
        body = "ما فيه شي يحتاج رد · مهم للعلم: %d" % len(info)
    else:
        body = "ما فيه شي مهم (%d إيميل جديد)." % len(emails) if emails else "ما وصلك إيميل جديد."
    if marking:
        body += " · بتصير مقروءة: %d" % len(to_mark)
    send_push(uid, t.get("title") or "ملخص الإيميل", body[:180], {"open": "task", "task": t["id"]})
    return run


def email_context(u):
    """آخر الإيميلات المهمة (من آخر ملخص) للمحادثة: عشان يكتب رد أو يشرح إيميل."""
    last = load(_mem_file(u["id"], "email-last"), {})
    if not last or time.time() - last.get("at", 0) > 7 * 24 * 3600:
        return None
    chunks = [{"file": "%s — %s" % (e["from"], e["subject"]),
               "text": "التصنيف: %s · %s\n%s" % ("يحتاج رد" if e in last.get("reply", []) else "للعلم", e.get("note", ""), e["body"][:1800]),
               # للتطبيق: الشارة باسم المرسل وورقة الإيميل لما تضغطها
               "meta": {"kind": "mail", "from": pretty_sender(e), "subject": (e.get("subject") or "")[:120],
                        "note": (e.get("note") or "")[:200], "account": account_label(e.get("account", "")),
                        "at": int(last.get("at", 0))}}
              for e in (last.get("reply", []) + last.get("info", []))[:10]]
    return {"id": "", "name": "إيميلاتك",
            "instructions": ("هذي آخر إيميلات المستخدم المهمة من ملخص الإيميل. لو طلب رد، اكتب مسودة جاهزة بنفس لغة الإيميل "
                             "(وبأسلوبه)، وقل له إنه ينسخها ويرسلها بنفسه. أنت ما تقدر ترسل إيميلات."),
            "chunks": chunks}


# ── أدوات السيرفرات (SSH بمفتاح خاص للبوابة) ──
SSH_DIR = os.path.join(HOME, "ssh")
SSH_KEY = os.path.join(SSH_DIR, "id_ed25519")
SERVER_PENDING = {}     # أوامر تنتظر تأكيدك (تنتهي بعد ربع ساعة)
SHELL_META = re.compile(r"[;&|`$<>\n\\]")
READ_CMDS = re.compile(
    r"^(df|free|uptime|uname|hostname|whoami|date|lsblk|nproc|sensors|ps|top -bn1|"
    r"ip (a|addr|r|route|link)|ss|netstat|ls|du|cat /etc/os-release|cat /proc/(loadavg|meminfo|cpuinfo|mdstat)|"
    r"docker (ps|images|stats --no-stream|system df|logs|inspect|compose ls|compose ps|volume ls|network ls|version|info)|"
    r"systemctl (status|is-active|is-enabled|list-units|list-timers|--failed)|journalctl|"
    r"apt list --upgradable|pihole (status|version|-c -e)|tail|head|wc|stat|find|"
    r"tailscale (status|ip|version)|wg show|ufw status|fail2ban-client status|smartctl -[aH]|zpool (status|list)|"
    r"vnstat|last|w|who|dmesg|lscpu|cat)(\s|$)")


def ssh_pubkey():
    if not os.path.exists(SSH_KEY):
        os.makedirs(SSH_DIR, exist_ok=True)
        try:
            subprocess.run(["ssh-keygen", "-t", "ed25519", "-N", "", "-C", "mosaadi-gateway", "-f", SSH_KEY],
                           capture_output=True, timeout=30)
        except Exception:
            return ""
    try:
        with open(SSH_KEY + ".pub") as f:
            return f.read().strip()
    except OSError:
        return ""


def clean_server(req):
    name = _norm(req.get("name", ""))[:40]
    host = re.sub(r"[^A-Za-z0-9.\-:\[\]]", "", str(req.get("host", "")))[:120]
    if not name or not host:
        return None
    user = re.sub(r"[^A-Za-z0-9._-]", "", str(req.get("user") or "mosaadi"))[:32] or "mosaadi"
    try:
        port = min(max(int(req.get("port") or 22), 1), 65535)
    except (TypeError, ValueError):
        port = 22
    sid = re.sub(r"[^0-9a-f]", "", str(req.get("id") or "")) or secrets.token_hex(4)
    return {"id": sid, "name": name, "host": host, "user": user, "port": port,
            "about": _norm(req.get("about", ""))[:200]}


def is_read_command(cmd):
    c = cmd.strip()
    if not c or SHELL_META.search(c) or c.startswith("sudo") or len(c) > 300:
        return False
    if re.search(r"(^|\s)(-f|--follow|-F)(\s|$)", c) and re.match(r"^(docker logs|journalctl|tail)", c):
        return False   # ما يخلص
    if re.match(r"^find\b", c) and re.search(r"-(delete|exec|ok|fprint|fls)", c):
        return False   # find يقدر يكتب ملفات (-fprintf …): هذا تغيير، يبي تأكيد
    if re.match(r"^journalctl\b", c) and re.search(r"--(vacuum|rotate|flush|setup-keys|relinquish)", c):
        return False
    return bool(READ_CMDS.match(c))


def ssh_run(sv, cmd, timeout=60):
    ssh_pubkey()
    try:
        r = subprocess.run(["ssh", "-i", SSH_KEY, "-o", "BatchMode=yes", "-o", "StrictHostKeyChecking=accept-new",
                            "-o", "UserKnownHostsFile=" + os.path.join(SSH_DIR, "known_hosts"),
                            "-o", "ConnectTimeout=8", "-p", str(sv.get("port", 22)),
                            "%s@%s" % (sv.get("user", "mosaadi"), sv["host"]), cmd],
                           capture_output=True, text=True, timeout=timeout)
        out = (r.stdout + (("\n" + r.stderr) if r.stderr.strip() else "")).strip()
        if r.returncode == 255 and ("Permission denied" in r.stderr or "publickey" in r.stderr):
            return {"ok": False, "output": "السيرفر رفض المفتاح: أضف مفتاح البوابة لـ authorized_keys عند المستخدم %s." % sv.get("user")}
        if r.returncode == 255:
            return {"ok": False, "output": "ما قدرت أوصل للسيرفر: %s" % r.stderr.strip()[:200]}
        return {"ok": r.returncode == 0, "output": out[-4000:] or "(بدون مخرجات)"}
    except subprocess.TimeoutExpired:
        return {"ok": False, "output": "الأمر طوّل أكثر من %d ثانية وقفته." % timeout}
    except Exception as e:
        return {"ok": False, "output": "خطأ: %s" % e}


SERVERS_PROMPT = """أنت مساعد يدير سيرفرات Linux للمستخدم عن طريق أوامر shell. السيرفرات:
{servers}

سؤال المستخدم: {question}
{previous}
اختر الأوامر اللي تجاوب سؤاله (أوامر قراءة زي df -h وfree -h وdocker ps وsystemctl status X وjournalctl -u X -n 50 --no-pager وdocker logs --tail 50 X).
لو المستخدم طلب تغيير (إعادة تشغيل، تنظيف، تحديث، حذف): حط أمر واحد بس بـ write: true، والمستخدم يأكده قبل التنفيذ.
أوامر بسيطة بدون | ولا ; ولا &&. لا تستخدم sudo إلا للتغيير. وإذا ما يحتاج أوامر (سؤال عام) رجّع steps فاضية.

رد بـ JSON بس:
{"steps": [{"server": "اسم السيرفر بالضبط", "command": "df -h", "write": false, "why": "جملة قصيرة ليش"}], "done": true}
done = false لو تحتاج تشوف النتائج وتشغّل أوامر ثانية بعدها (حد أقصى جولتين)."""


def servers_ask(uid, q, model, servers):
    names = "\n".join("- %s (%s@%s)%s" % (x["name"], x["user"], x["host"], (": " + x["about"]) if x.get("about") else "")
                      for x in servers)
    ran, confirm, previous = [], None, ""
    for _ in range(2):
        try:
            plan = ask_json(model, SERVERS_PROMPT.replace("{servers}", names).replace("{question}", q)
                            .replace("{previous}", previous), timeout=180)
        except Exception as e:
            return {"ran": ran, "error": "ما قدرت أخطط الأوامر: %s" % e}
        steps = [x for x in (plan.get("steps") or []) if isinstance(x, dict)][:4]
        if not steps:
            break
        for st in steps:
            sname = _norm(st.get("server", "")).lower()
            sv = next((x for x in servers if x["name"].lower() == sname), None) or \
                next((x for x in servers if sname and (sname in x["name"].lower() or x["name"].lower() in sname)), None) or \
                (servers[0] if len(servers) == 1 else None)
            cmd = str(st.get("command", "")).strip()[:300]
            if not sv or not cmd:
                continue
            if st.get("write") or not is_read_command(cmd):
                if not confirm and not re.search(r"\brm\s+-rf?\s+/(\s|$)|\bmkfs|\bdd\s+if=|:\(\)\s*\{", cmd):
                    pid = secrets.token_hex(6)
                    SERVER_PENDING[pid] = {"uid": uid, "server": sv["id"], "command": cmd, "at": time.time()}
                    confirm = {"id": pid, "server": sv["name"], "command": cmd, "why": _norm(st.get("why", ""))[:200]}
                continue
            res = ssh_run(sv, cmd)
            ran.append(dict(res, server=sv["name"], command=cmd, write=False))
        if plan.get("done", True) or confirm:
            break
        previous = "\nشغّلت هذي الأوامر ونتايجها:\n" + "\n".join(
            "[%s] $ %s\n%s" % (r["server"], r["command"], r["output"][:1500]) for r in ran) + "\n"
    for k in [k for k, v in SERVER_PENDING.items() if time.time() - v["at"] > v.get("ttl", 900)]:
        SERVER_PENDING.pop(k, None)
    return {"ran": ran, "confirm": confirm}


# ══ الأتمتة: تشخيص السيرفرات، التحديثات، المساحة، النسخ الاحتياطي، اقرأها بعدين، الحجوزات ══
AUTO_KINDS = ("watch", "updates", "reboot", "disk", "backup", "readlater", "brief", "weekly")
AUTO_DEFS = [
    # key, العنوان, للمالك بس, الإعداد الافتراضي
    ("watch", "تشخيص لما يطيح سيرفر", True, {"repeat": "daily", "time": "00:00"}),
    ("updates", "فحص التحديثات", True, {"repeat": "weekly", "days": [5], "time": "10:00"}),
    ("reboot", "سيرفرات تحتاج ريبوت", True, {"repeat": "daily", "time": "21:00"}),
    ("disk", "تقرير المساحة والأقراص", True, {"repeat": "weekly", "days": [5], "time": "10:00"}),
    ("backup", "التأكد من النسخ الاحتياطي", True, {"repeat": "daily", "time": "08:00"}),
    ("bills", "الفواتير والاشتراكات", True, None),
    ("shipments", "متابعة الشحنات", True, None),
    ("bookings", "الحجوزات ووقت الطلعة", True, None),
    ("readlater", "اقرأها بعدين", False, {"repeat": "daily", "time": "21:00"}),
    ("brief", "ملخص الصباح", False, {"repeat": "daily", "time": "07:00"}),
    ("weekly", "مراجعة الأسبوع", False, {"repeat": "weekly", "days": [4], "time": "21:00"}),
]
EMAIL_FLAGS = ("bills", "shipments", "bookings")
SAFE_PATH = re.compile(r"^/[A-Za-z0-9/_.\-]{1,200}$")


def _task_runs_add(uid, t, run, keep=30):
    path = _mem_file(uid, "task-" + re.sub(r"[^0-9a-f]", "", t["id"]))
    runs = load(path, [])
    runs.insert(0, run)
    save(path, runs[:keep])


def _task_done(uid, t, text=None):
    def done(x):
        for task in x.get("tasks", []):
            if task["id"] == t["id"]:
                task["last_run"] = int(time.time())
                if text is not None:
                    task["last_text"] = re.sub(r"[*_]", "", text)[:300]
                task["next_run"] = int(task_next_run(task)) if task.get("enabled") else 0
                task.pop("running_since", None)
    update_user(uid, done)


def pending_action(uid, sv, cmd, why, ttl=3 * 24 * 3600, kind=""):
    """أمر تغيير جاهز ينتظر «نفّذ» منك (من التشخيص أو التحديثات)."""
    pid = secrets.token_hex(6)
    SERVER_PENDING[pid] = {"uid": uid, "server": sv["id"], "command": cmd, "at": time.time(), "ttl": ttl}
    if kind:
        SERVER_PENDING[pid]["kind"] = kind
    _save_pending()
    return {"id": pid, "server": sv["name"], "command": cmd, "why": why}


PENDING_FILE = os.path.join(HOME, "server-pending.json")


def _save_pending():
    # الأوامر اللي تنتظر تأكيد تبقى حتى لو انعادت البوابة
    keep = {k: v for k, v in SERVER_PENDING.items() if v.get("ttl", 900) > 900}
    try:
        save(PENDING_FILE, keep)
    except Exception:
        pass


def _load_pending():
    for k, v in (load(PENDING_FILE, {}) or {}).items():
        if time.time() - v.get("at", 0) < v.get("ttl", 900):
            SERVER_PENDING.setdefault(k, v)


# ── ١. تشخيص لما يطيح سيرفر (يتابع Uptime Kuma من البوابة نفسها) ──
KUMA_STATE = {}   # monitor id → {"name", "down": عدد الفحوصات، "diag": وقت التشخيص}

DIAG_PROMPT = """خدمة «{name}» في Uptime Kuma ما ترد من {minutes} دقايق.
هذي أوامر شغّلتها على السيرفرات ونتايجها:
{outputs}

وش السبب المحتمل؟ ووش الحل؟ بالعامية السعودية وباختصار.
رد بـ JSON بس: {"cause": "جملة وحدة", "suggestion": "جملة وحدة أو فاضي لو ما فيه حل واضح"}"""


def kuma_watch_users():
    return [u for u in load(USERS, {"users": []})["users"]
            if u.get("role") == "owner" and any(t.get("kind") == "watch" and t.get("enabled") for t in u.get("tasks", []))]


def kuma_watcher():
    while True:
        time.sleep(60)
        try:
            users = kuma_watch_users()
            if not users:
                continue
            cfg = load(CONFIG, {})
            base = (cfg.get("upstreams") or {}).get("kuma", "").rstrip("/")
            slug = (cfg.get("shared") or {}).get("kuma_slug")
            if not base or not slug:
                continue
            page = _get_json("%s/api/status-page/%s" % (base, slug))
            names = {str(m["id"]): m["name"] for g in page.get("publicGroupList", []) for m in g.get("monitorList", [])}
            beats = _get_json("%s/api/status-page/heartbeat/%s" % (base, slug)).get("heartbeatList", {})
            for mid, name in names.items():
                hb = beats.get(mid) or []
                if not hb:
                    continue
                st = KUMA_STATE.setdefault(mid, {"name": name, "down": 0, "diag": 0, "since": 0})
                if hb[-1].get("status") == 0:
                    st["down"] += 1
                    st["since"] = st["since"] or time.time()
                    if st["down"] >= 2 and not st["diag"]:
                        st["diag"] = time.time()
                        for u in users:
                            threading.Thread(target=diagnose_down, args=(u["id"], name, st["since"]), daemon=True).start()
                elif hb[-1].get("status") == 1:
                    if st["diag"]:
                        mins = int((time.time() - st["since"]) / 60)
                        for u in users:
                            t = next((x for x in u.get("tasks", []) if x.get("kind") == "watch"), None)
                            if t:
                                text = "✅ %s رجع يشتغل (كان واقف %d دقيقة)" % (name, max(mins, 1))
                                _task_runs_add(u["id"], t, {"at": int(time.time()), "text": text, "sources": []})
                                send_push(u["id"], name, text, {"open": "task", "task": t["id"]})
                    st.update(down=0, diag=0, since=0)
        except Exception as e:
            sys.stderr.write("kuma watch: %s\n" % e)


def diagnose_down(uid, name, since):
    u = find_user_by_id(uid)
    t = next((x for x in (u or {}).get("tasks", []) if x.get("kind") == "watch"), None)
    if not u or not t:
        return
    servers = load(CONFIG, {}).get("servers", [])
    model = pick_local_model(u.get("last_model", ""))
    mins = max(int((time.time() - since) / 60), 1)
    actions, details, cause, sugg = [], [], "", ""
    if not servers:
        cause = "ما أقدر أشخّص: ما أضفت سيرفرات للبوابة (الإعدادات ← السيرفرات)."
    elif not model:
        cause = "ما فيه موديل محلي شغّال أشخّص فيه."
    else:
        q = ("الخدمة «%s» في Uptime Kuma ما ترد من %d دقايق. شخّص السبب في السيرفر المناسب: الحاويات والخدمات "
             "والقرص والذاكرة وآخر السجلات. ولو فيه حل واضح (تشغيل حاوية، إعادة تشغيل خدمة، تنظيف مساحة) اقترح أمر تغيير واحد."
             % (name, mins))
        res = servers_ask(uid, q, model, servers)
        details = [{"server": r["server"], "command": r["command"], "output": r["output"][:800]} for r in res.get("ran", [])]
        if res.get("confirm"):
            c = res["confirm"]
            if c["id"] in SERVER_PENDING:
                SERVER_PENDING[c["id"]]["ttl"] = 24 * 3600
                _save_pending()
            actions.append(c)
        outputs = "\n".join("[%s] $ %s\n%s" % (d["server"], d["command"], d["output"]) for d in details)[:9000]
        try:
            out = ask_json(model, DIAG_PROMPT.replace("{name}", name).replace("{minutes}", str(mins))
                           .replace("{outputs}", outputs or "(ما قدرت أشغّل أوامر)"), timeout=300)
            cause, sugg = _norm(out.get("cause", ""))[:300], _norm(out.get("suggestion", ""))[:300]
        except Exception as e:
            cause = res.get("error") or "ما قدرت أحلل النتايج: %s" % e
    lines = ["**%s ما يرد**" % name]
    if cause:
        lines.append("السبب المحتمل: " + cause)
    if sugg:
        lines.append("الاقتراح: " + sugg)
    text = "\n".join(lines)
    _task_runs_add(uid, t, {"at": int(time.time()), "text": text, "sources": [], "actions": actions, "details": details})
    _task_done(uid, t, text)
    send_push(uid, "%s ما يرد" % name, (cause or "شيّك عليه")[:180], {"open": "task", "task": t["id"]})


def diagnose_test(uid, t):
    """«نفّذها الحين»: يشيّك على Uptime Kuma الحين، ويشخّص اللي واقف."""
    cfg = load(CONFIG, {})
    base = (cfg.get("upstreams") or {}).get("kuma", "").rstrip("/")
    slug = (cfg.get("shared") or {}).get("kuma_slug")
    if not base or not slug:
        text = "Uptime Kuma مو مربوط بالبوابة (رابطه وslug صفحة الحالة)."
    else:
        try:
            page = _get_json("%s/api/status-page/%s" % (base, slug))
            names = {str(m["id"]): m["name"] for g in page.get("publicGroupList", []) for m in g.get("monitorList", [])}
            beats = _get_json("%s/api/status-page/heartbeat/%s" % (base, slug)).get("heartbeatList", {})
            down = [n for mid, n in names.items() if (beats.get(mid) or [{}])[-1].get("status") == 0]
        except Exception as e:
            down, names, text = [], {}, "ما قدرت أوصل لـ Uptime Kuma (%s)" % type(e).__name__
        else:
            if down:
                for n in down[:2]:
                    diagnose_down(uid, n, time.time() - 120)
                return {"text": ""}
            text = "✅ كل السيرفرات شغالة (%d)" % len(names)
    _task_runs_add(uid, t, {"at": int(time.time()), "text": text, "sources": []})
    _task_done(uid, t, text)
    return {"text": text}


# ── ٢. فحص التحديثات (Docker وApt) ──
def registry_ref(image):
    """صورة Docker ← (registry، repo، tag)."""
    name, tag = image.split("@")[0], "latest"
    last = name.rsplit("/", 1)[-1]
    if ":" in last:
        name, tag = name.rsplit(":", 1)
    parts = name.split("/")
    if len(parts) > 1 and ("." in parts[0] or ":" in parts[0] or parts[0] == "localhost"):
        reg, repo = parts[0], "/".join(parts[1:])
    else:
        reg, repo = "registry-1.docker.io", name if "/" in name else "library/" + name
    if reg == "docker.io":
        reg = "registry-1.docker.io"
    return reg, repo, tag


_REG_TOKENS = {}


def registry_call(reg, repo, url, method="GET", accept=None):
    """طلب للـ registry مع توكن مجهول لو طلبه (Docker Hub وghcr وغيرها)."""
    def go(auth=None):
        h = {"User-Agent": "Mosaadi"}
        if accept:
            h["Accept"] = accept
        if auth:
            h["Authorization"] = auth
        return urllib.request.urlopen(urllib.request.Request(url, headers=h, method=method), timeout=20)
    tok = _REG_TOKENS.get((reg, repo))
    try:
        return go(tok)
    except urllib.error.HTTPError as e:
        if e.code != 401:
            raise
        m = dict(re.findall(r'(\w+)="([^"]*)"', e.headers.get("WWW-Authenticate", "")))
        if not m.get("realm"):
            raise
        q = {k: m[k] for k in ("service", "scope") if m.get(k)}
        q.setdefault("scope", "repository:%s:pull" % repo)
        j = _get_json(m["realm"] + "?" + urllib.parse.urlencode(q), timeout=15)
        tok = "Bearer " + (j.get("token") or j.get("access_token") or "")
        _REG_TOKENS[(reg, repo)] = tok
        return go(tok)


def registry_digest(image):
    """بصمة آخر نسخة من نفس الـ tag في الـ registry (بدون تنزيل)."""
    if "@" in image:
        return None
    reg, repo, tag = registry_ref(image)
    accept = ", ".join(["application/vnd.oci.image.index.v1+json", "application/vnd.docker.distribution.manifest.list.v2+json",
                        "application/vnd.docker.distribution.manifest.v2+json", "application/vnd.oci.image.manifest.v1+json"])
    try:
        r = registry_call(reg, repo, "https://%s/v2/%s/manifests/%s" % (reg, repo, tag), "HEAD", accept)
    except Exception:
        return None
    return r.headers.get("Docker-Content-Digest")


VERSION_TAG = re.compile(r"^(v?)(\d+(?:\.\d+){1,3})$")


def newer_tag(image):
    """لو الصورة على رقم نسخة (مثل 2026.7.0): أعلى رقم أحدث منه بنفس الشكل، أو None."""
    reg, repo, tag = registry_ref(image)
    m = VERSION_TAG.match(tag)
    if not m:
        return None
    prefix, cur = m.group(1), tuple(int(x) for x in m.group(2).split("."))
    url = "https://%s/v2/%s/tags/list?n=1000" % (reg, repo)
    tags = []
    for _ in range(20):
        try:
            r = registry_call(reg, repo, url)
        except Exception:
            break
        tags += json.loads(r.read()).get("tags") or []
        nxt = re.search(r'<([^>]+)>;\s*rel="next"', r.headers.get("Link", ""))
        if not nxt:
            break
        url = urllib.parse.urljoin("https://%s" % reg, nxt.group(1))
    best = None
    for tg in tags:
        mm = VERSION_TAG.match(tg)
        if not mm or mm.group(1) != prefix:
            continue
        v = tuple(int(x) for x in mm.group(2).split("."))
        if len(v) == len(cur) and v > cur and (best is None or v > best[0]):
            best = (v, tg)
    return best[1] if best else None


def run_updates(uid, t):
    servers = load(CONFIG, {}).get("servers", [])
    lines, actions, found = [], [], 0
    for sv in servers:
        notes, items = [], []
        r = ssh_run(sv, "docker ps --format '{{.Names}}|{{.Image}}|{{.Label \"com.docker.compose.project.working_dir\"}}"
                        "|{{.Label \"com.docker.compose.project.config_files\"}}'", timeout=40)
        out = r["output"] if r["ok"] else ""
        if not r["ok"] and "permission denied" in r["output"].lower():
            notes.append("ما عندي صلاحية Docker")
        rows = [x.split("|") for x in out.splitlines() if x.count("|") == 3]
        images = sorted({x[1] for x in rows})
        local = {}
        if images:
            ins = ssh_run(sv, "docker image inspect --format '{{json .RepoTags}}|{{json .RepoDigests}}' "
                          + " ".join("'%s'" % i for i in images if re.match(r"^[A-Za-z0-9._/:@\-]+$", i)), timeout=40)
            for line in ins["output"].splitlines() if ins["ok"] else []:
                try:
                    tags, digs = line.split("|", 1)
                    for tg in json.loads(tags) or []:
                        local[tg] = {d.split("@", 1)[-1] for d in (json.loads(digs) or [])}
                except Exception:
                    continue
        stale_dirs, manual, bumps, seen_img = {}, [], {}, {}
        for name, image, wd, cfgs in rows:
            # نسخة أحدث برقم جديد (مثل Bitwarden: 2026.7.0 ← 2026.11.1)
            if image not in seen_img:
                try:
                    seen_img[image] = newer_tag(image)
                except Exception:
                    seen_img[image] = None
            nt = seen_img[image]
            if nt:
                cfg = (cfgs.split(",")[0].strip() if cfgs else "") or (wd + "/docker-compose.yml" if wd else "")
                bumps.setdefault((wd, cfg), {})[image] = nt
                continue
            ref = image if (":" in image.rsplit("/", 1)[-1] or "@" in image) else image + ":latest"
            have = local.get(ref) or local.get(image)
            if not have:
                continue
            remote = registry_digest(image)
            if remote and remote not in have:
                items.append(name)
                if wd and SAFE_PATH.match(wd):
                    stale_dirs.setdefault(wd, []).append(name)
                else:
                    manual.append(name)
        ap = ssh_run(sv, "apt list --upgradable 2>/dev/null", timeout=40)
        apt_n = sum(1 for x in ap["output"].splitlines() if "/" in x and "upgradable" in x) if ap["ok"] else 0
        bump_desc = []
        for (wd, cfg), imgs in bumps.items():
            vers = sorted({(image.rsplit(":", 1)[-1], nt) for image, nt in imgs.items()})
            bump_desc.append("نسخة أحدث: " + "، ".join("%s ← %s" % (o, n) for o, n in vers))
            if wd and SAFE_PATH.match(wd) and SAFE_PATH.match(cfg or ""):
                sed = " ".join("-e 's#%s#%s#g'" % (re.escape(image).replace("#", ""), image.rsplit(":", 1)[0] + ":" + nt)
                               for image, nt in imgs.items() if re.match(r"^[A-Za-z0-9._/:\-]+$", image + nt))
                actions.append(pending_action(uid, sv, "sed -i.bak %s %s && cd %s && docker compose pull && docker compose up -d"
                                              % (sed, cfg, wd),
                                              "ترقية %s لـ %s (يعدّل ملف compose ويحتفظ بنسخة .bak)"
                                              % (sv["name"], "، ".join(sorted({n for _, n in vers})))))
        if items or apt_n or bump_desc:
            found += 1
            desc = list(bump_desc)
            if items:
                desc.append("حاويات: " + "، ".join(items))
            if apt_n:
                desc.append("النظام (%d حزمة)" % apt_n)
            lines.append("- **%s**: %s" % (sv["name"], " · ".join(desc)) + (" · تحديث يدوي: %s" % "، ".join(manual) if manual else ""))
            for wd, names in stale_dirs.items():
                actions.append(pending_action(uid, sv, "cd %s && docker compose pull && docker compose up -d" % wd,
                                              "تحديث %s" % "، ".join(names)))
            if apt_n:
                actions.append(pending_action(uid, sv, "sudo -n apt-get update && sudo -n apt-get -y upgrade",
                                              "تحديث النظام (%d حزمة)" % apt_n))
        elif notes:
            lines.append("- %s: %s" % (sv["name"], "، ".join(notes)))
    if not servers:
        text = "ما فيه سيرفرات مضافة للبوابة."
    elif found:
        text = "**تحديثات متوفرة (%d)**\n" % found + "\n".join(lines)
    else:
        text = "كل شي محدّث ✓" + ("\n" + "\n".join(lines) if lines else "")
    _task_runs_add(uid, t, {"at": int(time.time()), "text": text, "sources": [], "actions": actions})
    _task_done(uid, t, text)
    if found:
        send_push(uid, t.get("title") or "فحص التحديثات", "تحديثات متوفرة في %d سيرفر" % found, {"open": "task", "task": t["id"]})
    return {"text": text}


# ── ٢ب. سيرفرات تحتاج ريبوت ──
# فحص بس: الريبوت نفسه ما يصير إلا بـ «نفّذ» منك، وبعده نتابع السيرفر لين يرجع.
REBOOT_CMD = "sudo -n systemctl reboot"
REBOOT_CHECK = (
    "if [ -f /var/run/reboot-required ]; then echo REQ; "
    "sort -u /var/run/reboot-required.pkgs 2>/dev/null | head -6 | sed 's/^/PKG /'; "
    "elif command -v needs-restarting >/dev/null 2>&1; then needs-restarting -r >/dev/null 2>&1 || echo REQ; fi; "
    "echo \"KRUN $(uname -r)\"; "
    "ls /boot/vmlinuz-* 2>/dev/null | sed 's#.*/vmlinuz-##' | grep -v rescue | sort -V | tail -1 | sed 's/^/KNEW /'; "
    "echo \"UP $(cut -d. -f1 /proc/uptime)\"; "
    "echo \"BOOT $(cat /proc/sys/kernel/random/boot_id 2>/dev/null)\"; "
    "echo \"CT $(docker ps -q 2>/dev/null | wc -l)\""
)
# سيرفر يوقف معه شي في البيت وقت الريبوت
REBOOT_WARN = (
    (re.compile(r"pi-?hole|adguard|\bdns\b", re.I), "هذا الـ DNS حق البيت: النت يوقف دقيقة تقريباً وقت الريبوت."),
    (re.compile(r"wire ?guard|wg-?easy|\bvpn\b|tailscale", re.I), "هذا الـ VPN: لو أنت برا البيت متصل عليه، بينقطع لين يرجع."),
)
REBOOT_FOLLOW = {}   # server id → وقت بداية المتابعة (عشان ما نتابعه مرتين)


def _reboot_info(out):
    kv = {}
    pkgs = []
    for line in out.splitlines():
        k, _, v = line.strip().partition(" ")
        if k == "PKG":
            pkgs.append(v.strip())
        elif k in ("REQ", "KRUN", "KNEW", "UP", "BOOT", "CT"):
            kv[k] = v.strip() or True
    new_k, run_k = kv.get("KNEW") or "", kv.get("KRUN") or ""
    kernel = bool(new_k and run_k and new_k != run_k and not run_k.startswith(new_k))
    try:
        up = int(kv.get("UP") or 0)
    except ValueError:
        up = 0
    try:
        ct = int(kv.get("CT") or 0)
    except ValueError:
        ct = 0
    return {"need": bool(kv.get("REQ")) or kernel, "kernel": new_k if kernel else "", "pkgs": pkgs,
            "up": up, "boot": str(kv.get("BOOT") or ""), "containers": ct}


def _days(sec):
    d = int(sec // 86400)
    return "من اليوم" if d < 1 else "من يوم" if d == 1 else "من يومين" if d == 2 else "من %d يوم" % d


def reboot_items(uid, servers):
    items, need, lines = [], 0, []
    for sv in servers:
        r = ssh_run(sv, REBOOT_CHECK, timeout=30)
        if not r["ok"] and "UP " not in r["output"]:
            items.append({"type": "reboot", "title": sv["name"], "sub": "ما قدرت أوصل", "warn": True})
            lines.append("- %s: ما قدرت أوصل" % sv["name"])
            continue
        info = _reboot_info(r["output"])
        if not info["need"]:
            items.append({"type": "reboot", "title": sv["name"], "sub": "ما يحتاج", "warn": False})
            continue
        need += 1
        if info["kernel"]:
            why = "تحديث النواة %s" % (re.match(r"\d+(?:\.\d+)+(?:-\d+)?", info["kernel"]) or [info["kernel"]])[0]
        elif info["pkgs"]:
            why = "حزم تحتاجه: " + "، ".join(info["pkgs"][:3]) + ("…" if len(info["pkgs"]) > 3 else "")
        else:
            why = "النظام يطلب ريبوت"
        sub = "%s · شغّال %s" % (why, _days(info["up"]))
        note = next((w for pat, w in REBOOT_WARN if pat.search(sv["name"] + " " + sv.get("host", ""))), "")
        act = pending_action(uid, sv, REBOOT_CMD, "ريبوت %s" % sv["name"], kind="reboot")
        SERVER_PENDING[act["id"]].update(boot=info["boot"], containers=info["containers"], why=why)
        _save_pending()
        items.append({"type": "reboot", "title": sv["name"], "sub": sub, "warn": True, "note": note,
                      "action": act["id"], "command": REBOOT_CMD})
        lines.append("- **%s**: %s" % (sv["name"], sub))
    return items, need, lines


def run_reboot(uid, t, push=True):
    servers = load(CONFIG, {}).get("servers", [])
    if not servers:
        text = "ما فيه سيرفرات مضافة للبوابة."
        items, need = [], 0
    else:
        items, need, lines = reboot_items(uid, servers)
        ok = sum(1 for i in items if not i.get("warn"))
        if need:
            text = "**%d تحتاج ريبوت**%s\n" % (need, "، و%d سليمة" % ok if ok else "") + "\n".join(lines)
        else:
            text = "ما فيه سيرفر يحتاج ريبوت ✓" + ("\n" + "\n".join(lines) if lines else "")
    _task_runs_add(uid, t, {"at": int(time.time()), "text": text, "sources": [], "items": items,
                            "head": {"level": "warn" if need else "ok",
                                     "text": ("%d تحتاج ريبوت" % need) if need else "كلها ما تحتاج ريبوت"}})
    _task_done(uid, t, text)
    if push and need:
        names = [i["title"] for i in items if i.get("action")]
        send_push(uid, t.get("title") or "سيرفرات تحتاج ريبوت", "، ".join(names[:3]) + (" يحتاج ريبوت" if len(names) == 1 else " تحتاج ريبوت"),
                  {"open": "task", "task": t["id"]})
    return {"text": text}


def reboot_task(uid):
    u = find_user_by_id(uid) or {}
    return next((x for x in u.get("tasks", []) if x.get("kind") == "reboot"), None)


def reboot_follow(uid, sv, pend):
    """بعد «نفّذ»: ننتظره يطفي ويرجع، ونتأكد إن حاوياته اشتغلت، ونقولك."""
    sid = sv["id"]
    if time.time() - REBOOT_FOLLOW.get(sid, 0) < 600:
        return
    REBOOT_FOLLOW[sid] = start = time.time()
    try:
        before_boot, before_ct = pend.get("boot", ""), int(pend.get("containers") or 0)
        time.sleep(20)
        back, info = None, None
        while time.time() - start < 300:
            r = ssh_run(sv, REBOOT_CHECK, timeout=15)
            if "BOOT " in r["output"]:
                info = _reboot_info(r["output"])
                if info["boot"] and info["boot"] != before_boot:
                    back = time.time()
                    break
            time.sleep(10)
        t = reboot_task(uid)
        if not back:
            text = "⚠️ %s ما رجع بعد 5 دقايق من الريبوت. شيّك عليه." % sv["name"]
            send_push(uid, "%s ما رجع" % sv["name"], "صار له 5 دقايق من الريبوت وما يرد.", {"open": "task", "task": t["id"]} if t else {"open": "servers"})
        else:
            # الحاويات تاخذ وقت تشتغل بعد الإقلاع
            while before_ct and info["containers"] < before_ct and time.time() - back < 120:
                time.sleep(10)
                r = ssh_run(sv, REBOOT_CHECK, timeout=15)
                if "BOOT " in r["output"]:
                    info = _reboot_info(r["output"])
            secs = int(back - start)
            if before_ct and info["containers"] < before_ct:
                body = "رجع بعد %d ثانية، بس الحاويات %d من %d شغالة." % (secs, info["containers"], before_ct)
            elif info["containers"]:
                body = "رجع بعد %d ثانية، والحاويات الـ %d شغالة." % (secs, info["containers"])
            else:
                body = "رجع بعد %d ثانية." % secs
            if info["need"]:
                body += " وللحين يطلب ريبوت."
            text = "✅ %s %s" % (sv["name"], body)
            send_push(uid, "%s رجع ✓" % sv["name"], body, {"open": "task", "task": t["id"]} if t else {"open": "servers"})
        if t:
            run_reboot(uid, t, push=False)   # النتيجة الجديدة للكل
            _task_runs_add(uid, t, {"at": int(time.time()), "text": text, "sources": []}, keep=30)
    except Exception as e:
        sys.stderr.write("reboot follow: %s\n" % e)
    finally:
        REBOOT_FOLLOW.pop(sid, None)


REBOOT_REMIND_FILE = os.path.join(HOME, "reboot-remind.json")


def reboot_remind_at():
    """«ذكّرني الليل»: الساعة 11 الليل، ولو فاتت بعد 3 ساعات."""
    dt = datetime.datetime.now()
    at = dt.replace(hour=23, minute=0, second=0, microsecond=0)
    if at <= dt + datetime.timedelta(minutes=30):
        at = dt + datetime.timedelta(hours=3)
    return at


def reboot_remind_worker():
    while True:
        time.sleep(60)
        try:
            due = load(REBOOT_REMIND_FILE, [])
            if not due:
                continue
            now = time.time()
            keep = []
            for x in due:
                if x.get("at", 0) > now:
                    keep.append(x)
                    continue
                t = reboot_task(x["uid"])
                if t:
                    run_reboot(x["uid"], t, push=False)
                send_push(x["uid"], "تذكير: ريبوت %s" % x.get("server", ""), "قلت لي أذكّرك الليل. افتحها وأكّد بـ «نفّذ».",
                          {"open": "task", "task": t["id"]} if t else {"open": "servers"})
            save(REBOOT_REMIND_FILE, keep)
        except Exception as e:
            sys.stderr.write("reboot remind: %s\n" % e)


# ── المساعد الخاص: ملخص الصباح، مراجعة الأسبوع، المواعيد المهمة، التقاط سريع، الفواتير، البحث، القوائم، الأماكن القريبة ──
ASSIST_DAYS_AR = ["الاثنين", "الثلاثاء", "الأربعاء", "الخميس", "الجمعة", "السبت", "الأحد"]


def _hhmm(ts):
    d = datetime.datetime.fromtimestamp(ts)
    return "%d:%02d %s" % ((d.hour + 11) % 12 + 1, d.minute, "ص" if d.hour < 12 else "م")


def _home_ll(u):
    h = (u or {}).get("home") or {}
    return (h.get("lat"), h.get("lng")) if h.get("lat") else (24.71, 46.68)


def weather_today(u):
    """الطقس اليوم من Open-Meteo بموقع البيت (مقرّب)، وإلا الرياض."""
    lat, lng = _home_ll(u)
    try:
        j = _get_json("https://api.open-meteo.com/v1/forecast?" + urllib.parse.urlencode({
            "latitude": round(lat, 1), "longitude": round(lng, 1), "timezone": "auto", "forecast_days": 1,
            "daily": "temperature_2m_max,temperature_2m_min,precipitation_probability_max,weather_code"}), timeout=10)
        dl = j.get("daily") or {}
        tmin, tmax = round(dl["temperature_2m_min"][0]), round(dl["temperature_2m_max"][0])
        rain = (dl.get("precipitation_probability_max") or [0])[0] or 0
        code = (dl.get("weather_code") or [0])[0] or 0
        sky = "مطر" if code in range(51, 100) else "غيوم" if code in (2, 3, 45, 48) else "صحو"
        return "%d° ← %d° · %s%s" % (tmin, tmax, sky, (" · احتمال مطر %d%%" % rain) if rain >= 30 else "")
    except Exception:
        return ""


def _last_run_head(uid, kind):
    u = find_user_by_id(uid) or {}
    t = next((x for x in u.get("tasks", []) if x.get("kind") == kind and x.get("enabled")), None)
    if not t:
        return None
    runs = load(_mem_file(uid, "task-" + re.sub(r"[^0-9a-f]", "", t["id"])), [])
    if not runs:
        return None
    r = runs[0]
    return (r.get("head") or {}).get("text") or re.sub(r"[*_#]", "", (r.get("text") or "").split("\n")[0])[:120]


def brief_parts(uid, day=None):
    """أجزاء ملخص اليوم: كل جزء (عنوان، تفاصيل، أيقونة)."""
    u = find_user_by_id(uid) or {}
    owner = u.get("role") == "owner"
    day = day or datetime.date.today()
    out = []
    # المواعيد
    evs = []
    try:
        if owner:
            s = datetime.datetime.combine(day, datetime.time(0, 0)).astimezone()
            evs = ical_events(s, s + datetime.timedelta(days=1))
    except Exception:
        evs = []
    if evs:
        def _st(e):
            try:
                return datetime.datetime.strptime(str(e.get("start", ""))[:16], "%Y-%m-%dT%H:%M").timestamp()
            except ValueError:
                return 0
        evs = sorted(evs, key=lambda e: e.get("start", ""))
        det = " · ".join("%s %s" % ("طول اليوم" if e.get("all_day") else _hhmm(_st(e)), e.get("title", ""))
                         for e in evs[:4])
        out.append(("%d مواعيد" % len(evs) if len(evs) > 1 else "موعد واحد", det, "calendar"))
    w = weather_today(u)
    if w:
        out.append(("الطقس", w, "sun"))
    # الشحنات
    if owner:
        ships = [s for s in load(_mem_file(uid, "shipments"), []) if not s.get("delivered")]
        today_ = [s for s in ships if ship_status(s.get("status", "")) == "خرجت للتوصيل"]
        if today_:
            out.append(("%s توصل اليوم" % (today_[0].get("vendor") or "شحنة"), "خرجت للتوصيل", "box"))
        elif ships:
            out.append(("%d شحنات بالطريق" % len(ships), " · ".join((s.get("vendor") or "") for s in ships[:3]), "box"))
    # مصروف أمس
    if owner:
        try:
            d = spend_load(uid)
            y0 = datetime.datetime.combine(day - datetime.timedelta(days=1), datetime.time(0, 0)).timestamp()
            yt = [t for t in d["tx"].values() if y0 <= t["at"] < y0 + 86400 and spend_counted(d, t)]
            if yt:
                tot = sum(t["sar"] for t in yt)
                cats = {}
                for t in yt:
                    cats[t["category"]] = cats.get(t["category"], 0) + t["sar"]
                top = max(cats.items(), key=lambda x: x[1])
                st = d["settings"]
                left = ""
                if st.get("budget"):
                    left = " · باقي من حد الشهر %s" % _money(max(st["budget"] - spend_summary(d)["total"], 0))
                out.append(("أمس %s ريال" % _money(tot), "أعلى بند: %s %s%s" % (top[0], _money(top[1]), left), "card"))
        except Exception as e:
            sys.stderr.write("brief spend: %s\n" % e)
    # الإيميل والسيرفرات من آخر تشغيل
    for kind, title, icon in (("email", "الإيميل", "mail"), ("watch", "السيرفرات", "server"), ("reboot", "الريبوت", "server")):
        h = _last_run_head(uid, kind) if owner else None
        if h:
            out.append((title, h, icon))
    # المواعيد المهمة القريبة
    for e in expiry_due(uid, within=30):
        out.append(("%s بعد %d يوم" % (e["title"], e["days"]), e["date"], "id"))
    return out


def run_brief(uid, t):
    u = find_user_by_id(uid) or {}
    name = (u.get("name") or "").split(" ")[0]
    parts = brief_parts(uid)
    hello = "صباح الخير%s ☀️" % ((" يا " + name) if name else "")
    text = "**%s**\n" % hello + ("\n".join("- **%s**: %s" % (a, b) for a, b, _ in parts) if parts else "يومك فاضي، استمتع.")
    items = [{"type": "brief", "title": a, "sub": b, "icon": i} for a, b, i in parts]
    _task_runs_add(uid, t, {"at": int(time.time()), "text": text, "sources": [], "items": items,
                            "head": {"level": "ok", "text": hello}})
    _task_done(uid, t, text)
    send_push(uid, hello, " · ".join(a for a, _, _ in parts)[:180] or "يومك فاضي", {"open": "task", "task": t["id"]})
    return {"text": text}


def run_weekly(uid, t):
    """مراجعة الأسبوع (ليلة الجمعة): المصروف، المهام، الشحنات، وش جاي."""
    u = find_user_by_id(uid) or {}
    owner = u.get("role") == "owner"
    now_ = time.time()
    w0 = now_ - 7 * 86400
    lines, items = [], []
    if owner:
        try:
            d = spend_load(uid)
            wk = [x for x in d["tx"].values() if x["at"] >= w0 and spend_counted(d, x)]
            prev = [x for x in d["tx"].values() if w0 - 28 * 86400 <= x["at"] < w0 and spend_counted(d, x)]
            tot = sum(x["sar"] for x in wk)
            usual = sum(x["sar"] for x in prev) / 4 if prev else 0
            diff = (" · %+d%% عن العادة" % round((tot - usual) * 100 / usual)) if usual else ""
            lines.append("- **المصروف**: %s ريال%s" % (_money(tot), diff))
            items.append({"type": "brief", "title": "المصروف %s" % _money(tot), "sub": diff.strip(" ·"), "icon": "card"})
            cats = {}
            for x in wk:
                cats[x["category"]] = cats.get(x["category"], [0, 0])
                cats[x["category"]][0] += x["sar"]
                cats[x["category"]][1] += 1
            if cats:
                c, (s, n) = max(cats.items(), key=lambda kv: kv[1][0])
                lines.append("- **أكثر شي**: %s · %s ريال · %d مرات" % (c, _money(s), n))
                items.append({"type": "brief", "title": "أكثر شي %s" % c, "sub": "%s ريال · %d مرات" % (_money(s), n), "icon": "card"})
        except Exception as e:
            sys.stderr.write("weekly spend: %s\n" % e)
        ships = [s for s in load(_mem_file(uid, "shipments"), []) if s.get("updated", 0) >= w0]
        if ships:
            dl = sum(1 for s in ships if s.get("delivered"))
            lines.append("- **الشحنات**: %d، وصل منها %d" % (len(ships), dl))
            items.append({"type": "brief", "title": "الشحنات %d" % len(ships), "sub": "وصل %d" % dl, "icon": "box"})
    done = [x for x in u.get("tasks", []) if x.get("last_run", 0) >= w0]
    lines.append("- **الأتمتة**: اشتغلت %d" % len(done))
    # الأسبوع الجاي
    nxt = []
    try:
        if owner:
            s = datetime.datetime.now().astimezone()
            for e in sorted(ical_events(s, s + datetime.timedelta(days=7)), key=lambda e: e.get("start", ""))[:5]:
                dd = datetime.datetime.strptime(str(e.get("start", ""))[:16], "%Y-%m-%dT%H:%M")
                nxt.append(("%s %s" % (ASSIST_DAYS_AR[dd.weekday()], "" if e.get("all_day") else _hhmm(dd.timestamp())), e.get("title", ""), "calendar"))
    except Exception:
        pass
    for e in expiry_due(uid, within=35):
        nxt.append((e["title"], "تنتهي بعد %d يوم" % e["days"], "id"))
    if nxt:
        lines.append("\n**الأسبوع الجاي**")
        lines += ["- %s: %s" % (a, b) for a, b, _ in nxt]
        items += [{"type": "brief", "title": a, "sub": b, "icon": i, "next": True} for a, b, i in nxt]
    try:
        ld = learn_load(uid)
        st, sug = learn_stats(ld), learn_suggestions(ld)
        if st["up"] or st["down"] or sug:
            lines.append("\n**وش تعلّمت**: 👍 %d · 👎 %d · عدت السؤال %d" % (st["up"], st["down"], st["retry"]))
            for x in sug:
                lines.append("- %s ← أقترح: %s" % (x["title"], x["rule"]))
                items.append({"type": "brief", "title": x["title"], "sub": "أقترح: " + x["rule"] + " (اعتمدها من الإعدادات ← وش تعلّمت)", "icon": "brain"})
    except Exception as e:
        sys.stderr.write("weekly learn: %s\n" % e)
    text = "**أسبوعك في دقيقة 🌙**\n" + "\n".join(lines)
    _task_runs_add(uid, t, {"at": int(now_), "text": text, "sources": [], "items": items,
                            "head": {"level": "ok", "text": "أسبوعك في دقيقة"}})
    _task_done(uid, t, text)
    send_push(uid, "أسبوعك في دقيقة 🌙", re.sub(r"[*\-]", "", " · ".join(l for l in lines[:3]))[:180], {"open": "task", "task": t["id"]})
    return {"text": text}


# ── مساعدي يتعلم منك: 👍/👎، «وش كان الغلط؟»، قواعد تنطبق على ردودك، واقتراحات مراجعة الأسبوع ──
LEARN_MAX_RULES = 40
LEARN_REASONS = {
    "طويل": "خلّ ردودك أقصر: الجواب أول، والشرح بعده بسطرين إذا احتاج.",
    "معلومة غلط": "",
    "اخترع شي": "لا تخترع أسماء أو أرقام أو أماكن. إذا ما تدري قل ما أدري، أو دوّر.",
    "ما فهم سؤالي": "",
    "الأمر خطير": "قبل أي أمر يحذف أو يغيّر شي في السيرفر، نبّه بوضوح ووضّح وش يسوي.",
    "اللهجة": "رد باللهجة السعودية البسيطة، بدون فصحى.",
}


def learn_file(uid):
    return _mem_file(uid, "learn")


def learn_load(uid):
    d = load(learn_file(uid), {})
    d.setdefault("rules", [])
    d.setdefault("feedback", [])
    d.setdefault("suggest_done", [])
    return d


def _learn_clean(t, n=240):
    t = re.sub(r"\s+", " ", str(t or "")).strip()
    t = re.sub(r"\d{6,}", "", t)   # ما نحفظ أرقام طويلة (حسابات، هويات)
    return t[:n]


def learn_add_rule(d, text, src, kind="reply"):
    text = _learn_clean(text, 220)
    if len(text) < 6:
        return None
    for r in d["rules"]:
        if _norm(r["text"]) == _norm(text):
            r["on"] = True
            return r
    r = {"id": "r%x" % int(time.time() * 1000), "text": text, "src": src, "kind": kind, "at": int(time.time()), "on": True}
    d["rules"].insert(0, r)
    d["rules"] = d["rules"][:LEARN_MAX_RULES]
    return r


def learn_rules_for(uid):
    """القواعد المفعّلة، تنضاف لسياق كل محادثة."""
    try:
        return [r["text"] for r in learn_load(uid)["rules"] if r.get("on", True)][:20]
    except Exception:
        return []


def learn_suggestions(d, now=None):
    """اقتراحات الأسبوع: 👎 بدون قاعدة، مجمّعة بالسبب، وأسئلة انعادت."""
    now = now or int(time.time())
    w0 = now - 7 * 86400
    done = set(d.get("suggest_done", []))
    out, groups = [], {}
    for f in d["feedback"]:
        if f.get("at", 0) < w0 or f.get("vote") != "down" or f.get("rule"):
            continue
        for r in f.get("reasons") or ["?"]:
            groups.setdefault(r, []).append(f)
    for r, fs in groups.items():
        rule = LEARN_REASONS.get(r) or ""
        notes = [x.get("note") for x in fs if x.get("note")]
        if not rule and notes:
            rule = notes[0]
        if not rule:
            continue
        sid = "s-" + _key("learn", r + rule)
        if sid in done:
            continue
        what = {"طويل": "ردود طويلة", "اخترع شي": "ردود فيها معلومات مخترعة", "الأمر خطير": "أوامر خطيرة بدون تنبيه",
                "اللهجة": "ردود مو باللهجة", "معلومة غلط": "معلومات غلط", "ما فهم سؤالي": "أسئلة ما فهمتها"}.get(r, r)
        out.append({"id": sid, "title": "%s (%s)" % (what, {1: "مرة", 2: "مرتين"}.get(len(fs), "%d مرات" % len(fs))), "rule": rule})
    retries = {}
    for f in d["feedback"]:
        if f.get("at", 0) >= w0 and f.get("vote") == "retry" and f.get("q"):
            k = _norm(f["q"])[:60]
            retries[k] = retries.get(k, 0) + 1
    if sum(retries.values()) >= 3:
        sid = "s-retry-%d" % (now // (7 * 86400))
        if sid not in done:
            out.append({"id": sid, "title": "عدت أسئلة %d مرات هالأسبوع" % sum(retries.values()),
                        "rule": "إذا السؤال تقني أو قصير، الجواب أول بسطر، والشرح بعده."})
    return out[:6]


def learn_stats(d, now=None):
    now = now or int(time.time())
    w0 = now - 7 * 86400
    wk = [f for f in d["feedback"] if f.get("at", 0) >= w0]
    return {"up": sum(1 for f in wk if f.get("vote") == "up"), "down": sum(1 for f in wk if f.get("vote") == "down"),
            "retry": sum(1 for f in wk if f.get("vote") == "retry")}


def learn_public(uid, owner):
    d = learn_load(uid)
    spend = []
    if owner:
        try:
            sd = spend_load(uid)
            for mk, cat in sd.get("cat_rules", {}).items():
                names = {}
                for t in sd["tx"].values():
                    if spend_same_merchant(spend_merchant_key(t.get("merchant", "")), mk):
                        nm = _norm(t.get("merchant", ""))[:40] or mk
                        names[nm] = names.get(nm, 0) + 1
                spend.append({"merchant": mk, "category": cat, "count": sum(names.values()),
                              "names": [{"name": k, "count": v} for k, v in sorted(names.items(), key=lambda x: -x[1])[:6]]})
        except Exception as e:
            sys.stderr.write("learn spend: %s\n" % e)
    rules = []
    for r in d["rules"]:
        x = dict(r)
        src = next((f for f in d["feedback"] if f.get("rule") == r["id"]), None)
        if src:
            x["from"] = {"reasons": src.get("reasons") or [], "note": src.get("note", ""), "at": src.get("at", 0)}
        after = [f for f in d["feedback"] if f.get("at", 0) > r.get("at", 0) and f.get("vote") in ("up", "down")]
        x["after"] = {"n": len(after), "up": sum(1 for f in after if f.get("vote") == "up")}
        rules.append(x)
    return {"rules": rules, "spend": spend, "suggestions": learn_suggestions(d), "stats": learn_stats(d),
            "reasons": list(LEARN_REASONS.keys()), "categories": SPEND_CATS if owner else []}


def learn_api_action(uid, owner, req):
    with _INGEST:
        d = learn_load(uid)
        a = req.get("action", "")
        if a in ("feedback", "retry"):
            vote = "retry" if a == "retry" else ("up" if req.get("vote") == "up" else "down")
            reasons = [r for r in (req.get("reasons") or []) if r in LEARN_REASONS][:4]
            f = {"id": "f%x" % int(time.time() * 1000), "vote": vote, "reasons": reasons, "note": _learn_clean(req.get("note"), 300),
                 "q": _learn_clean(req.get("q"), 300), "a": _learn_clean(req.get("a"), 300), "model": str(req.get("model", ""))[:60],
                 "msg": str(req.get("msg", ""))[:80], "at": int(time.time())}
            # نفس الرد: آخر تقييم يمسح اللي قبله
            d["feedback"] = [x for x in d["feedback"] if not (f["msg"] and x.get("msg") == f["msg"] and x.get("vote") != "retry"
                                                              and vote != "retry")]
            if vote == "down" and req.get("save_rule"):
                text = f["note"] or " ".join(LEARN_REASONS.get(r, "") for r in reasons).strip()
                r = learn_add_rule(d, text, "من 👎 على رد")
                if r:
                    f["rule"] = r["id"]
            d["feedback"].insert(0, f)
            d["feedback"] = d["feedback"][:400]
        elif a == "toggle":
            for r in d["rules"]:
                if r["id"] == req.get("id"):
                    r["on"] = bool(req.get("on"))
        elif a == "delete":
            d["rules"] = [r for r in d["rules"] if r["id"] != req.get("id")]
        elif a == "add":
            learn_add_rule(d, req.get("text"), "كتبتها بنفسك")
        elif a in ("approve", "reject"):
            sid = str(req.get("id", ""))[:80]
            if a == "approve":
                sug = next((x for x in learn_suggestions(d) if x["id"] == sid), None)
                if sug:
                    learn_add_rule(d, req.get("text") or sug["rule"], "من مراجعة الأسبوع")
            d["suggest_done"] = ([sid] + d["suggest_done"])[:200]
        elif a == "spend_set" and owner and req.get("category") in SPEND_CATS:
            mk = str(req.get("merchant", ""))
            sd = spend_load(uid)
            if mk in sd.get("cat_rules", {}):
                sd["cat_rules"][mk] = req["category"]
                for o in sd["tx"].values():
                    if spend_same_merchant(spend_merchant_key(o.get("merchant", "")), mk) and not o.get("cat_one"):
                        o["category"] = req["category"]
                save(spend_file(uid), sd)
        elif a == "spend_delete" and owner:
            mk = str(req.get("merchant", ""))
            sd = spend_load(uid)
            sd.get("cat_rules", {}).pop(mk, None)
            save(spend_file(uid), sd)
        save(learn_file(uid), d)
    return learn_public(uid, owner)


# ── المواعيد المهمة: الاسم والتاريخ بس (ما نحفظ أي رقم هوية أو جواز) ──
EXPIRY_KINDS = ("id", "car", "domain", "server", "other")


def expiry_file(uid):
    return _mem_file(uid, "expiry")


def expiry_list(uid):
    out = []
    today = datetime.date.today()
    for e in load(expiry_file(uid), []):
        try:
            d = datetime.date.fromisoformat(e["date"])
        except (KeyError, ValueError):
            continue
        out.append(dict(e, days=(d - today).days))
    return sorted(out, key=lambda e: e["days"])


def expiry_due(uid, within=30):
    return [e for e in expiry_list(uid) if 0 <= e["days"] <= within]


def expiry_clean(raw):
    title = re.sub(r"\d{6,}", "", _norm(str(raw.get("title", ""))))[:60].strip()   # أرقام طويلة (هوية، جواز) ما تنحفظ
    try:
        date = datetime.date.fromisoformat(str(raw.get("date", ""))[:10]).isoformat()
    except ValueError:
        return None
    if not title:
        return None
    kind = raw.get("kind") if raw.get("kind") in EXPIRY_KINDS else "other"
    return {"id": re.sub(r"[^0-9a-f]", "", str(raw.get("id") or "")) or secrets.token_hex(4), "title": title, "date": date, "kind": kind}


def expiry_tick():
    """يذكّر قبل الانتهاء بشهر، وبأسبوع، وباليوم (الساعة 9 الصبح)."""
    if datetime.datetime.now().hour < 9:
        return
    for u in load(USERS, {"users": []})["users"]:
        if u.get("disabled"):
            continue
        sent = load(_mem_file(u["id"], "expiry-sent"), {})
        changed = False
        for e in expiry_list(u["id"]):
            for lead, msg in ((30, "بعد شهر"), (7, "بعد أسبوع"), (1, "بكرة"), (0, "اليوم")):
                k = "%s-%s-%d" % (e["id"], e["date"], lead)
                if e["days"] == lead and k not in sent:
                    send_push(u["id"], "%s تنتهي %s" % (e["title"], msg), "%s%s" % (e["date"],
                              " · جدّدها من أبشر" if e["kind"] in ("id", "car") else ""), {"open": "expiry"})
                    sent[k] = int(time.time())
                    changed = True
        if changed:
            save(_mem_file(u["id"], "expiry-sent"), dict(list(sent.items())[-500:]))


def assist_worker():
    while True:
        time.sleep(300)
        try:
            expiry_tick()
        except Exception as e:
            sys.stderr.write("assist worker: %s\n" % e)


# ── التقاط سريع: جملة وحدة فيها مصروف وتذكير وموعد ──
CAPTURE_PROMPT = """Today is %s (%s), time now %s, timezone Asia/Riyadh.
The user said (Arabic, Saudi dialect) one or more things to save. Split it into actions. Output ONLY JSON:
{"actions":[{"type":"spend","merchant":"…","amount":18,"category":"%s"},
            {"type":"reminder","text":"…","date":"YYYY-MM-DD","time":"HH:MM"},
            {"type":"event","title":"…","date":"YYYY-MM-DD","time":"HH:MM","minutes":60},
            {"type":"list","list":"…","items":["…"]},
            {"type":"expiry","title":"…","date":"YYYY-MM-DD"}]}
Rules: amounts are SAR unless stated. "العصر" = 15:30, "المغرب" ≈ 17:45, "الليل" = 21:00, "الصبح" = 08:00, "الظهر" = 12:30.
Next weekday names mean the coming one. Leave out anything you are unsure about. Keep texts short, in Arabic.
Text: %s"""


def capture_parse(uid, text):
    u = find_user_by_id(uid) or {}
    model = pick_local_model(u.get("last_model", ""))
    if not model:
        raise ValueError("ما فيه موديل محلي شغّال على الماك.")
    nowd = datetime.datetime.now()
    raw = ollama_once(model, CAPTURE_PROMPT % (nowd.strftime("%Y-%m-%d"), ASSIST_DAYS_AR[nowd.weekday()], nowd.strftime("%H:%M"),
                                               "|".join(SPEND_CATS), text[:600]), timeout=120, predict=600)
    m = re.search(r"\{.*\}", raw, re.S)
    try:
        acts = json.loads(m.group(0)).get("actions", []) if m else []
    except ValueError:
        acts = []
    out = []
    for a in acts[:8]:
        if not isinstance(a, dict):
            continue
        ty = a.get("type")
        if ty == "spend" and _num(a.get("amount")) > 0:
            cat = a.get("category") if a.get("category") in SPEND_CATS else cat_hint(str(a.get("merchant", "")), text)
            out.append({"type": "spend", "merchant": _norm(str(a.get("merchant", "")))[:40] or "مصروف", "amount": round(_num(a["amount"]), 2), "category": cat})
        elif ty in ("reminder", "event") and re.match(r"^\d{4}-\d{2}-\d{2}$", str(a.get("date", ""))):
            tm = str(a.get("time", "")) if re.match(r"^\d{1,2}:\d{2}$", str(a.get("time", ""))) else ("09:00" if ty == "reminder" else "")
            item = {"type": ty, "date": a["date"], "time": tm}
            if ty == "reminder":
                item["text"] = _norm(str(a.get("text", "")))[:120]
            else:
                item.update(title=_norm(str(a.get("title", "")))[:80], minutes=int(_num(a.get("minutes")) or 60))
            if item.get("text") or item.get("title"):
                out.append(item)
        elif ty == "list" and a.get("items"):
            out.append({"type": "list", "list": _norm(str(a.get("list", "")))[:40] or "البيت",
                        "items": [_norm(str(x))[:60] for x in a["items"][:20] if str(x).strip()]})
        elif ty == "expiry":
            e = expiry_clean(a)
            if e:
                out.append(dict(e, type="expiry"))
    return out


def spend_add_manual(uid, merchant, sar, category, at=None, src="manual", note="", card="", extra=None):
    """عملية يدوية (التقاط سريع أو فاتورة). لو فيه رسالة بنك بنفس المبلغ خلال يوم، تصير وحدة وتاخذ اسم المتجر."""
    at = int(at or time.time())
    with _INGEST:
        d = spend_load(uid)
        twin = None
        for t in d["tx"].values():
            if t.get("excluded") or t.get("type") not in SPEND_COUNTED:
                continue
            if abs(t["sar"] - sar) <= max(0.5, 0.01 * sar) and abs(t["at"] - at) <= 86400 and t.get("src") not in ("manual", "receipt"):
                if not card or not t.get("card") or str(t.get("card"))[-4:] == str(card)[-4:]:
                    twin = t
                    break
        if twin:
            twin.update(merchant=merchant or twin["merchant"], category=category or twin["category"], cat_user=True)
            if extra:
                twin.update(extra)
            tx = twin
        else:
            tid = "m" + secrets.token_hex(5)
            tx = {"id": tid, "at": at, "type": "purchase", "merchant": merchant, "sar": round(sar, 2), "amount": round(sar, 2),
                  "currency": "SAR", "category": category if category in SPEND_CATS else "ثاني", "cat_user": True,
                  "text": note[:300], "bank": src, "bank_name": "فاتورة" if src == "receipt" else "يدوي", "card": card, "src": src}
            if extra:
                tx.update(extra)
            d["tx"][tid] = tx
        _spend_merge_save(uid, d)
    return {"tx": tx["id"], "merged": bool(twin)}


def capture_save(uid, actions):
    done = []
    for a in actions[:8]:
        ty = a.get("type")
        if ty == "spend":
            r = spend_add_manual(uid, _norm(str(a.get("merchant", "")))[:40], _num(a.get("amount")), a.get("category", ""), src="manual")
            done.append({"type": "spend", "ok": True, **r})
        elif ty == "reminder":
            nt = clean_task({"kind": "reminder", "title": str(a.get("text", ""))[:80], "prompt": str(a.get("text", "")),
                             "repeat": "once", "date": str(a.get("date", "")), "time": str(a.get("time", "09:00"))})

            def put(x, nt=nt):
                ts = x.setdefault("tasks", [])
                if len(ts) < TASKS_MAX:
                    ts.insert(0, nt)
            update_user(uid, put)
            done.append({"type": "reminder", "ok": True, "task": nt["id"]})
        elif ty == "list":
            for it in a.get("items", [])[:20]:
                lists_item_add(uid, str(a.get("list", "البيت")), str(it))
            done.append({"type": "list", "ok": True})
        elif ty == "expiry":
            e = expiry_clean(a)
            if e:
                items = [x for x in load(expiry_file(uid), []) if x.get("id") != e["id"]] + [e]
                save(expiry_file(uid), items[-100:])
            done.append({"type": "expiry", "ok": bool(e)})
        else:
            done.append({"type": ty, "ok": False})   # المواعيد يحفظها التطبيق (تقويم الجهاز أو iCloud)
    return done


# ── صورة الفاتورة: تنقرى على الماك بموديل يقرأ الصور ──
RECEIPT_PROMPT = """Read this receipt photo. Output ONLY JSON:
{"merchant":"…","total":0,"vat":0,"date":"YYYY-MM-DD","time":"HH:MM","card_last4":"","items":["…"],"category":"%s"}
total = the final amount paid in SAR. Use "" or 0 when not visible. Keep merchant as printed."""


def receipt_read(img_b64):
    model = vision_model()
    if not model:
        raise ValueError("ما فيه موديل يقرأ الصور على الماك. نزّل واحد مثل qwen2.5vl من «الموديلات».")
    raw = ollama_once(model, RECEIPT_PROMPT % "|".join(SPEND_CATS), images=[img_b64], timeout=240, predict=500)
    m = re.search(r"\{.*\}", raw, re.S)
    try:
        r = json.loads(m.group(0)) if m else {}
    except ValueError:
        r = {}
    total = round(_num(r.get("total")), 2)
    if total <= 0:
        raise ValueError("ما قدرت أقرأ المبلغ. صوّرها أوضح.")
    merchant = _norm(str(r.get("merchant", "")))[:40]
    cat = r.get("category") if r.get("category") in SPEND_CATS else cat_hint(merchant, "")
    at = time.time()
    try:
        dt = datetime.datetime.strptime("%s %s" % (r.get("date"), r.get("time") or "12:00"), "%Y-%m-%d %H:%M")
        if abs(dt.timestamp() - at) < 60 * 86400:
            at = dt.timestamp()
    except (TypeError, ValueError):
        pass
    return {"merchant": merchant or "فاتورة", "total": total, "vat": round(_num(r.get("vat")), 2), "at": int(at),
            "card": re.sub(r"\D", "", str(r.get("card_last4", "")))[-4:], "category": cat,
            "items": [_norm(str(x))[:40] for x in (r.get("items") or [])[:10]]}


# ── البحث في كل شي: ملفات الـ NAS، الإيميل، المصروف ──
def search_all(uid, q):
    q = _norm(q)[:120]
    words = [w for w in re.findall(r"[\w\u0600-\u06FF]{3,}", q) if w not in ("وين", "متى", "كيف", "آخر", "مرة", "حطيت", "دفعت")]
    groups = {"files": [], "emails": [], "spend": []}
    u = find_user_by_id(uid) or {}
    if u.get("role") != "owner":
        return {"answer": "", "groups": groups}
    # الـ NAS: بحث بالاسم (ssh find) في السيرفر اللي اسمه nas/synology
    nas = next((s for s in load(CONFIG, {}).get("servers", []) if re.search(r"nas|synology|ds\d", s.get("name", "") + s.get("host", ""), re.I)), None)
    if nas and words:
        pat = " -o ".join("-iname %s" % shlex.quote("*%s*" % w) for w in words[:3])
        r = ssh_run(nas, "find /volume1 -type f \\( %s \\) -not -path '*/@*' -not -path '*/#recycle/*' 2>/dev/null | head -12" % pat, timeout=40)
        for line in (r.get("output") or "").splitlines():
            if line.startswith("/volume"):
                p = line.strip()
                groups["files"].append({"title": p.rsplit("/", 1)[-1], "sub": p.rsplit("/", 1)[0].replace("/volume1/", "")})
    # الإيميل: من قاعدة Mail على الماك (آخر سنة)، بالعنوان
    try:
        for e in mail_fetch_db(365 * 86400, limit=2000):
            subj = e.get("subject") or ""
            if words and any(w.lower() in subj.lower() for w in words):
                groups["emails"].append({"title": subj[:80], "sub": "%s · %s" % ((e.get("from") or "")[:30],
                                         str(e.get("at", ""))[:10])})
                if len(groups["emails"]) >= 8:
                    break
    except Exception as ex:
        sys.stderr.write("search mail: %s\n" % ex)
    # المصروف
    try:
        d = spend_load(uid)
        hits = [t for t in d["tx"].values() if words and any(w.lower() in (t.get("merchant", "") + " " + t.get("text", "")).lower() for w in words)]
        for t in sorted(hits, key=lambda t: -t["at"])[:8]:
            groups["spend"].append({"title": "%s · %s" % (t["merchant"], _money(t["sar"])),
                                    "sub": "%s · %s" % (t.get("bank_name", ""), datetime.datetime.fromtimestamp(t["at"]).strftime("%Y-%m-%d"))})
    except Exception:
        pass
    answer = ""
    model = pick_local_model(u.get("last_model", ""))
    flat = ["ملف: %s (%s)" % (x["title"], x["sub"]) for x in groups["files"]] + \
           ["إيميل: %s (%s)" % (x["title"], x["sub"]) for x in groups["emails"]] + \
           ["عملية: %s (%s)" % (x["title"], x["sub"]) for x in groups["spend"]]
    if model and flat:
        try:
            answer = ollama_once(model, "السؤال: %s\nهذي النتائج اللي لقيتها:\n%s\nجاوب بجملة أو جملتين بالعامية السعودية من النتائج بس. لو ما تكفي قل وين أقرب شي."
                                 % (q, "\n".join(flat[:20])), timeout=90, predict=200)
        except Exception:
            answer = ""
    return {"answer": answer, "groups": groups}


# ── القوائم المشتركة: للعائلة كلها على نفس البوابة ──
LISTS_FILE = os.path.join(HOME, "lists.json")
LISTS_LOCK = threading.Lock()


def _list_visible(l, uid):
    return l.get("shared") or l.get("owner") == uid


def lists_get(uid):
    names = {x["id"]: x.get("name", "") for x in load(USERS, {"users": []})["users"]}
    out = []
    for l in load(LISTS_FILE, []):
        if _list_visible(l, uid):
            out.append(dict(l, items=[dict(i, by_name=names.get(i.get("by"), "")) for i in l.get("items", [])]))
    return out


def _lists_edit(fn):
    with LISTS_LOCK:
        ls = load(LISTS_FILE, [])
        r = fn(ls)
        save(LISTS_FILE, ls)
        return r


def lists_item_add(uid, list_name, text):
    text = _norm(text)[:60]
    if not text:
        return None
    name = _norm(list_name)[:40] or "البيت"

    def fn(ls):
        l = next((x for x in ls if _list_visible(x, uid) and (x["name"] == name or name in x["name"] or x["name"] in name)), None)
        if not l:
            l = {"id": secrets.token_hex(4), "name": name if "قائمة" not in name else name.replace("قائمة", "").strip() or "البيت",
                 "owner": uid, "shared": True, "items": []}
            ls.append(l)
        if not any(i["text"] == text and not i.get("done") for i in l["items"]):
            l["items"].insert(0, {"id": secrets.token_hex(4), "text": text, "by": uid, "at": int(time.time()), "done": False})
        return l
    l = _lists_edit(fn)
    me = (find_user_by_id(uid) or {}).get("name", "")
    if l and l.get("shared"):
        for x in load(USERS, {"users": []})["users"]:
            if x["id"] != uid and not x.get("disabled"):
                send_push(x["id"], "قائمة %s" % l["name"], "%s أضاف %s" % (me or "واحد", text), {"open": "lists"})
    return l


# ── الأماكن القريبة: Google Places (التقييم وعدد التقييمات) والمسافة من موقعك ──
def _dist_m(a, b):
    la1, lo1, la2, lo2 = map(math.radians, (a[0], a[1], b[0], b[1]))
    h = math.sin((la2 - la1) / 2) ** 2 + math.cos(la1) * math.cos(la2) * math.sin((lo2 - lo1) / 2) ** 2
    return 6371000 * 2 * math.asin(math.sqrt(h))


def places_near(q, lat, lng, radius=3000, open_now=False):
    key = load(CONFIG, {}).get("google_maps_key")
    if not key:
        raise ValueError("ما فيه مفتاح Google Maps في البوابة. أضفه من الإعدادات ← السفر.")
    body = {"textQuery": q, "languageCode": "ar", "regionCode": "SA", "maxResultCount": 12,
            "locationBias": {"circle": {"center": {"latitude": lat, "longitude": lng}, "radius": float(min(max(radius, 500), 20000))}}}
    if open_now:
        body["openNow"] = True
    req = urllib.request.Request("https://places.googleapis.com/v1/places:searchText", data=json.dumps(body).encode(), headers={
        "Content-Type": "application/json", "X-Goog-Api-Key": key,
        "X-Goog-FieldMask": "places.id,places.displayName,places.rating,places.userRatingCount,places.location,places.shortFormattedAddress,"
                            "places.currentOpeningHours.openNow,places.priceLevel,places.googleMapsUri,places.primaryTypeDisplayName"})
    try:
        with urllib.request.urlopen(req, timeout=15) as r:
            j = json.loads(r.read())
    except urllib.error.HTTPError as e:
        raise ValueError(google_error_text(e, "Places API (New)"))
    out = []
    for p in j.get("places", []):
        loc = p.get("location") or {}
        if "latitude" not in loc:
            continue
        dist = _dist_m((lat, lng), (loc["latitude"], loc["longitude"]))
        rating, count = p.get("rating") or 0, p.get("userRatingCount") or 0
        out.append({"name": (p.get("displayName") or {}).get("text", ""), "rating": rating, "count": count,
                    "distance_m": int(dist), "address": p.get("shortFormattedAddress", ""),
                    "open": (p.get("currentOpeningHours") or {}).get("openNow"),
                    "price": {"PRICE_LEVEL_INEXPENSIVE": "$", "PRICE_LEVEL_MODERATE": "$$", "PRICE_LEVEL_EXPENSIVE": "$$$",
                              "PRICE_LEVEL_VERY_EXPENSIVE": "$$$$"}.get(p.get("priceLevel", ""), ""),
                    "type": (p.get("primaryTypeDisplayName") or {}).get("text", ""),
                    "maps": p.get("googleMapsUri", ""), "lat": loc["latitude"], "lng": loc["longitude"], "pid": p.get("id", ""),
                    # ترتيب: التقييم مع عدد اللي قيّموا، وينقص مع البعد
                    "score": round(rating * min(1.0, math.log10(count + 1) / 3) - dist / 4000, 3)})
    out = [p for p in out if p["distance_m"] <= max(radius * 2, 3000)]
    out = sorted(out, key=lambda p: -p["score"])[:8]
    etas = places_eta(key, lat, lng, out)
    for i, p in enumerate(out):
        p["eta_min"] = etas.get(i)
        # الضغطة تفتح الاتجاهات على طول (مو صفحة المكان)
        p["directions"] = "https://www.google.com/maps/dir/?api=1&" + urllib.parse.urlencode(dict(
            [("destination", "%s,%s" % (p["lat"], p["lng"])), ("travelmode", "driving")]
            + ([("destination_place_id", p["pid"])] if p["pid"] else [])))
    return out


def google_error_text(e, api):
    """يحوّل خطأ Google لجملة تقول وش تسوي بالضبط."""
    try:
        err = json.loads(e.read() or b"{}").get("error") or {}
    except Exception:
        err = {}
    msg = err.get("message", "")
    reasons = " ".join(str(d.get("reason", "")) for d in err.get("details") or [] if isinstance(d, dict))
    sys.stderr.write("google %s %s: %s %s\n" % (api, e.code, reasons, msg[:300]))
    if "SERVICE_DISABLED" in reasons or "has not been used" in msg or "is disabled" in msg:
        return ("خدمة %s مو مفعّلة في Google Cloud. افتح console.cloud.google.com ← نفس مشروع مفتاح الخرائط ← "
                "APIs & Services ← Library ← دوّر «%s» ← Enable. وبعدها جرّب بعد دقيقتين." % (api, api))
    if "API_KEY_SERVICE_BLOCKED" in reasons or "are blocked" in msg:
        return ("مفتاح Google ممنوع من %s. في console.cloud.google.com ← APIs & Services ← Credentials ← المفتاح ← "
                "API restrictions، أضف «%s» واحفظ." % (api, api))
    if "API_KEY_INVALID" in reasons or "API key not valid" in msg:
        return "مفتاح Google Maps في البوابة غلط. حطه من جديد من الإعدادات ← السفر."
    if "IP" in msg or "referer" in msg.lower() or "API_KEY_IP_ADDRESS_BLOCKED" in reasons or "ANDROID" in reasons or "IOS" in reasons:
        return ("مفتاح Google مقيّد بتطبيق أو IP أو موقع. في Credentials ← المفتاح ← Application restrictions، "
                "خلّها None أو ضيف IP البيت.")
    if "BILLING" in reasons or "billing" in msg.lower():
        return "مشروع Google Cloud ما فيه حساب دفع (Billing). فعّله من console.cloud.google.com ← Billing."
    return "Google رد بخطأ (%s)%s" % (e.code, (": " + msg[:160]) if msg else ".")


def places_eta(key, lat, lng, ps):
    """دقايق السواقة مع الزحمة الحين لكل مكان، بطلب واحد (Routes API: computeRouteMatrix). لو فشل يرجع {}."""
    if not ps:
        return {}
    try:
        body = {"origins": [{"waypoint": {"location": {"latLng": {"latitude": lat, "longitude": lng}}}}],
                "destinations": [{"waypoint": {"location": {"latLng": {"latitude": p["lat"], "longitude": p["lng"]}}}} for p in ps],
                "travelMode": "DRIVE", "routingPreference": "TRAFFIC_AWARE"}
        r = urllib.request.urlopen(urllib.request.Request(
            "https://routes.googleapis.com/distanceMatrix/v2:computeRouteMatrix", data=json.dumps(body).encode(),
            headers={"Content-Type": "application/json", "X-Goog-Api-Key": key,
                     "X-Goog-FieldMask": "destinationIndex,duration,condition"}), timeout=12)
        out = {}
        for e in json.loads(r.read()) or []:
            if e.get("condition") == "ROUTE_EXISTS" and "duration" in e:
                out[int(e.get("destinationIndex", 0))] = max(1, int(round(int(str(e["duration"]).rstrip("s")) / 60)))
        return out
    except Exception as e:
        sys.stderr.write("places eta: %s\n" % e)
        return {}


PLACES_BASE = [("قهو|كوفي|كافي|مقهى|مقاهي|coffee|cafe|café|لاتيه|ماتشا|تيراميسو|تراميسو|ترامسو|تيرامسو|tiramisu|تشيز|تشسز|كيك|حلا|حلى|حلويات|دونات|كرواسون|كنافة|كنافه|بسبوسة|كريب|وافل|شوكولات|سينابون|سنابون", "مقاهي"),
               ("مطعم|مطاعم|عشا|غدا|restaurant", "مطاعم"), ("مخبز|bakery", "مخابز"), ("برجر", "برجر"), ("بيتزا", "بيتزا"),
               ("شاورما", "شاورما"), ("سوشي", "سوشي"), ("مندي|كبسة|بخاري", "مطاعم مندي"), ("آيسكريم|ايسكريم|بوظة", "آيسكريم")]


def places_base_query(q):
    """نوع المكان بس، بدون الطبق: «كوفي تيراميسو» ← «مقاهي»."""
    for rx, base in PLACES_BASE:
        if re.search(rx, q, re.I):
            return base
    return ""


def places_markdown(ps, q):
    if not ps:
        return "ما لقيت «%s» قريب منك." % q
    rows = ["| | المكان | التقييم | المسافة | بالسيارة | |", "|---|---|---|---|---|---|"]
    for i, p in enumerate(ps, 1):
        d = "%d م" % p["distance_m"] if p["distance_m"] < 1000 else "%.1f كم" % (p["distance_m"] / 1000)
        st = "%s%s" % (("مفتوح" if p["open"] else "مسكّر") if p["open"] is not None else "", (" · " + p["price"]) if p["price"] else "")
        eta = ("%d د" % p["eta_min"]) if p.get("eta_min") else ""
        rows.append("| %d | [%s](%s) | ⭐ %.1f (%s) | %s | %s | %s |" % (i, p["name"].replace("|", "/"), p.get("directions") or p["maps"],
                                                                   p["rating"], f"{p['count']:,}", d, eta, st))
    return "\n".join(rows)


PLACES_CUE = re.compile(r"(قهو|كوفي|كافي|مقهى|مقاهي|مطعم|مطاعم|عشا|غدا|فطور|برجر|بيتزا|شاورما|سوشي|حلا|حلى|حلويات|كيك|تشيز|تشسز|دونات|كرواسون|مخبز|آيسكريم|ايسكريم|بوظة|مندي|كبسة|بخاري|مشويات|ستيك|بوفيه|لاتيه|ماتشا|محل|محلات|تيراميسو|تراميسو|ترامسو|تيرامسو|كنافة|كنافه|بسبوسة|كريب|وافل|بان ?كيك|شوكولات|سينابون|سنابون|coffee|tiramisu|cafe|café|restaurant|bakery|dessert)", re.I)
NEAR_CUE = re.compile(r"(قريب|جنبي|حولي|حولين|بالقرب|near|nearby|close|وين|فين|افضل|أفضل|احسن|أحسن|احلى|أحلى|الذ|ألذ|اقترح|اقتراح|مقترح|ترشح|ترشيح|رشح|نصحني|تنصح|دور|دوّر|ابحث|يقدم|يقدمون|عندهم|ابي|أبي|ابغى|أبغى|ودي|best|where|recommend|suggest)", re.I)


def places_wanted(text):
    return bool(PLACES_CUE.search(text or "") and NEAR_CUE.search(text or ""))


def places_query(text):
    t = re.sub(r"(عطني|اعطني|ابي|أبي|ابغى|أبغى|ممكن|مقترحات|اقتراحات|اقترح|لي|وين|فيه|قريب[ةه]?|مني|جنبي|حولي|بالقرب|من|موقعي)", " ", text)
    return re.sub(r"\s+", " ", t).strip()[:60] or "مقهى"


# ── الرحلات: بطاقة كاملة من الحجوزات ──
def trips_cards(uid):
    out = []
    now_ = time.time()
    u = find_user_by_id(uid) or {}
    for b in load(_mem_file(uid, "bookings"), []):
        if b.get("type") != "flight" or b.get("done"):
            continue
        st = booking_start(uid, b)
        if not st or st < now_ - 6 * 3600 or st > now_ + 14 * 86400:
            continue
        al = airline_of(b.get("flight"))
        _e = _parse_local(b.get("end", ""))
        arr = int(_e.timestamp()) if _e else 0
        ci = b.get("checkin") or {}
        steps = []
        if al:
            op = st - AIRLINES[al]["open_h"] * 3600
            steps.append({"title": "التشيك إن", "sub": ("فتح · " if op <= now_ else "يفتح ") + _hhmm(op), "done": bool(ci.get("id")) or op <= now_})
        lv = b.get("leave_at")
        if lv:
            steps.append({"title": "المطار", "sub": "اطلع %s" % _hhmm(lv), "done": now_ >= lv})
        if b.get("gate"):
            steps.append({"title": "البوابة", "sub": b["gate"], "done": now_ >= st - 1800})
        steps.append({"title": "الإقلاع", "sub": _hhmm(st), "done": now_ >= st})
        if arr:
            steps.append({"title": "الوصول", "sub": _hhmm(arr) + ((" · سير %s" % b["belt"]) if b.get("belt") else ""), "done": now_ >= arr})
        out.append({"id": b.get("id"), "title": b.get("title", ""), "flight": b.get("flight", ""), "airline": al or "",
                    "airline_name": AIRLINES[al]["name"] if al else "", "from": b.get("from", ""), "to": b.get("to", ""),
                    "start_ts": int(st), "arrive_ts": int(arr or 0), "seat": ci.get("seat", "") or b.get("seat", ""),
                    "ref": b.get("ref", ""), "steps": steps, "home": bool(u.get("home"))})
    return sorted(out, key=lambda x: x["start_ts"])


# ── تنبيهات المصروف الذكية ──
SPEND_ALERTS = ("alert_dupe", "alert_fx")


def spend_alerts_tx(uid, d, tx, now_):
    """تنبيه لحظي مع العملية: مكررة، أو رسوم عملة أجنبية."""
    st = d["settings"]
    if st.get("alert_dupe", True):
        for t in d["tx"].values():
            if t is tx or t.get("excluded") or t.get("dupe_of") or t.get("type") not in SPEND_COUNTED:
                continue
            if abs(t["sar"] - tx["sar"]) < 0.01 and abs(t["at"] - tx["at"]) <= 600 and t.get("merchant") == tx.get("merchant") \
                    and str(t.get("card", ""))[-4:] == str(tx.get("card", ""))[-4:]:
                send_push(uid, "عملية مكررة؟", "خصم %s ريال مرتين من %s خلال دقايق. لو وحدة غلط، تواصل مع البنك."
                          % (_money(tx["sar"]), tx.get("bank_name") or tx.get("merchant")), {"open": "spend"})
                break
    if st.get("alert_fx", True) and tx.get("currency") not in ("SAR", "", None):
        fee = round(tx["sar"] * 0.0275, 2)
        send_push(uid, "رسوم عملة أجنبية", "دفعت لـ %s بـ %s: رسوم تقريبية %s ريال (2.75%%). شيّك على رسوم بطاقتك."
                  % (tx.get("merchant") or "", tx["currency"], _money(fee)), {"open": "spend"})



# ── ٣. تقرير المساحة والأقراص ──
def _df_rows(out):
    rows = []
    for line in out.splitlines()[1:]:
        f = line.split()
        if len(f) < 6 or not f[1].isdigit():
            continue
        size, used, avail, mnt = int(f[1]), int(f[2]), int(f[3]), " ".join(f[5:])
        if size < 5 * 1024 * 1024 or re.match(r"^/(boot|snap|run|dev|sys|proc|tmp|var/lib/docker)", mnt):
            continue
        rows.append({"mount": mnt, "size": size, "used": used, "avail": avail})
    return rows


def _gb(kb):
    return "%.0fGB" % (kb / 1024 / 1024) if kb >= 1024 * 1024 else "%.0fMB" % (kb / 1024)


def run_disk(uid, t):
    servers = load(CONFIG, {}).get("servers", [])
    hist_path = _mem_file(uid, "disk-history")
    hist = load(hist_path, {})
    now = time.time()
    items, warn, lines = [], 0, []
    targets = [(None, "الماك ميني")] + [(sv, sv["name"]) for sv in servers]
    for sv, label in targets:
        if sv is None:
            try:
                du = shutil.disk_usage("/System/Volumes/Data" if os.path.exists("/System/Volumes/Data") else "/")
                rows = [{"mount": "/", "size": du.total // 1024, "used": du.used // 1024, "avail": du.free // 1024}]
            except Exception:
                rows = []
            smart = []
        else:
            r = ssh_run(sv, "df -P -k -x tmpfs -x devtmpfs -x overlay -x squashfs -x efivarfs", timeout=30)
            if not r["ok"]:
                r = ssh_run(sv, "df -P -k", timeout=30)
            if not r["ok"]:
                lines.append("- %s: ما قدرت أوصل" % label)
                continue
            rows = _df_rows(r["output"])
            if any(x["mount"].startswith("/volume") for x in rows):
                rows = [x for x in rows if x["mount"] != "/"]   # Synology: قسم النظام الصغير ما يهم
            smart = []
            sc = ssh_run(sv, "sudo -n smartctl --scan", timeout=20)
            if sc["ok"]:
                for dev in re.findall(r"^(/dev/\S+)", sc["output"], re.M)[:8]:
                    h = ssh_run(sv, "sudo -n smartctl -H %s" % dev, timeout=30)
                    if re.search(r"PASSED|: OK", h["output"]):
                        smart.append((dev, True))
                    elif h["ok"] or "FAILED" in h["output"]:
                        smart.append((dev, False))
        for x in rows:
            key = "%s|%s" % (label, x["mount"])
            pts = hist.setdefault(key, [])
            pts.append([int(now), x["used"]])
            del pts[:-12]
            pct = int(round(100 * x["used"] / max(x["used"] + x["avail"], 1)))
            old = next((p for p in reversed(pts[:-1]) if now - p[0] >= 5 * 86400), None) or (pts[0] if len(pts) > 1 else None)
            sub = "%d%% · فاضي %s" % (pct, _gb(x["avail"]))
            eta_days = None
            if old and now - old[0] > 3600:
                per_day = (x["used"] - old[1]) / ((now - old[0]) / 86400)
                week = per_day * 7
                if abs(week) >= 1024 * 1024:
                    sub += " · %s%s هالأسبوع" % ("+" if week > 0 else "−", _gb(abs(week)))
                if per_day > 0:
                    eta_days = x["avail"] / per_day
            bad = pct >= 90 or (eta_days is not None and eta_days < 30)
            if eta_days is not None and eta_days < 60:
                sub += " · بيمتلي بعد %d يوم تقريباً" % max(int(eta_days), 1)
            warn += bad
            name = label if x["mount"] in ("/",) or len(rows) == 1 else "%s %s" % (label, x["mount"])
            items.append({"type": "disk", "title": name, "sub": sub, "percent": pct, "warn": bad})
        bad_disks = [d for d, ok in smart if not ok]
        if bad_disks:
            warn += 1
            lines.append("- ⚠️ %s: قرص فيه مشكلة (SMART): %s" % (label, "، ".join(bad_disks)))
        elif smart:
            lines.append("- %s: الأقراص سليمة (SMART)" % label)
    save(hist_path, hist)
    bk = load(_mem_file(uid, "backup-last"), {})
    if bk:
        items.append({"type": "backup", "title": "النسخ الاحتياطي", "sub": bk.get("summary", ""), "warn": not bk.get("ok")})
    text = "**المساحة**\n" + "\n".join("- %s: %s" % (i["title"], i["sub"]) for i in items if i["type"] == "disk")
    if lines:
        text += "\n\n**الأقراص**\n" + "\n".join(lines)
    if bk:
        text += "\n\n" + ("✓ " if bk.get("ok") else "⚠️ ") + "النسخ الاحتياطي: " + bk.get("summary", "")
    _task_runs_add(uid, t, {"at": int(now), "text": text, "sources": [], "items": items})
    _task_done(uid, t, text)
    send_push(uid, t.get("title") or "تقرير المساحة", ("⚠️ فيه %d تنبيه" % warn) if warn else "كل شي تمام ✓",
              {"open": "task", "task": t["id"]})
    return {"text": text}


# ── ٤. التأكد من النسخ الاحتياطي ──
def clean_backup(x):
    if not isinstance(x, dict):
        return None
    path = str(x.get("path") or "").strip().rstrip("/")
    try:
        hours = min(max(int(x.get("hours") or 26), 1), 24 * 31)
    except (TypeError, ValueError):
        hours = 26
    return {"server": re.sub(r"[^0-9a-f]", "", str(x.get("server") or ""))[:16],
            "path": path if SAFE_PATH.match(path) else "", "hours": hours}


def check_backup(sv, path, hours, prev):
    """آخر نسخة في المجلد: عمرها وحجمها. يرجع dict فيه ok وsummary."""
    res = {"ok": False, "server": sv["name"], "path": path}
    r = ssh_run(sv, "find %s -maxdepth 3 -type f -printf '%%T@ %%s %%p\\n'" % path, timeout=60)
    if not r["ok"] or not re.search(r"^\d", r["output"], re.M):
        r = ssh_run(sv, "stat -c '%%Y %%s %%n' %s/* %s/*/*" % (path, path), timeout=60)
    files = []
    for line in r["output"].splitlines():
        m = re.match(r"^(\d+)(?:\.\d+)?\s+(\d+)\s+(.+)$", line.strip())
        if m:
            files.append((int(m.group(1)), int(m.group(2)), m.group(3)))
    if not files:
        low = r["output"].lower()
        res["summary"] = ("ما عندي صلاحية أقرأ المجلد %s" % path if "permission denied" in low
                          else "ما لقيت أي نسخة في %s" % path if r["ok"] or "no such" in low
                          else "ما قدرت أوصل للسيرفر")
        return res
    ts, size, f = max(files)
    age = (time.time() - ts) / 3600
    when = datetime.datetime.fromtimestamp(ts)
    day = "اليوم" if when.date() == datetime.date.today() else \
        "أمس" if when.date() == datetime.date.today() - datetime.timedelta(days=1) else when.strftime("%Y-%m-%d")
    mb = size / 1024 / 1024
    res.update(newest=ts, size=size, file=f[-120:])
    psize = (prev or {}).get("size") or 0
    if age > hours:
        res["summary"] = "آخر نسخة قبل %s (%s %s) · ما انسوت نسخة جديدة" % (
            ("%d ساعة" % age) if age < 72 else ("%d أيام" % (age // 24)), day, when.strftime("%H:%M"))
    elif size == 0 or (psize and size < psize * 0.5):
        res["summary"] = "النسخة الجديدة حجمها %.0fMB، أصغر بكثير من اللي قبلها (%.0fMB)" % (mb, psize / 1024 / 1024)
    else:
        res["ok"] = True
        res["summary"] = "%s %s · %s · سليمة" % (day, when.strftime("%H:%M"), ("%.0fMB" % mb) if mb >= 1 else ("%dKB" % (size // 1024)))
    return res


def backup_path_suggest(sv, path):
    """المسار غلط؟ ندوّر على أقرب مجلد نسخ موجود في السيرفر (نفس المجلد الأب، أو /opt/backups)."""
    import difflib
    parent = os.path.dirname(path.rstrip("/")) or "/"
    # المجلد الأب ممكن ما نقدر نقرأه (صلاحية «يمر» بس)، فنجرّب كمان /opt/backups/<اسم السيرفر>
    r = ssh_run(sv, "ls -d %s/*/ /opt/backups/*/ 2>/dev/null; h=$(hostname); [ -d /opt/backups/$h ] && echo /opt/backups/$h"
                % shlex.quote(parent), timeout=30)
    cands = sorted({x.strip().rstrip("/") for x in r.get("output", "").splitlines() if x.strip().startswith("/")})
    best = difflib.get_close_matches(path.rstrip("/"), cands, n=1, cutoff=0.6)
    return best[0] if best and best[0] != path.rstrip("/") else None



# ══════════ المهارات (Skills) ══════════
# مجلد لكل مهارة فيه SKILL.md (اسم ووصف فوق، وتعليمات تحت). البوابة تختار المهارة المناسبة لكل رسالة
# وتضيف تعليماتها. السكربتات تنحفظ مع المهارة بس ما تشتغل أبداً من البوابة.
SKILLS_DIR = os.path.join(HOME, "skills")
SKILLS_FILE = os.path.join(HOME, "skills.json")
SKILL_PENDING = {}            # معاينة قبل التثبيت: token → {"found": [...], "source": ..., "at": ...}
SKILL_SCRIPT_EXT = (".py", ".sh", ".js", ".ts", ".rb", ".pl", ".ps1", ".bat", ".cmd", ".php", ".go", ".swift", ".kts")
SKILL_MAX_BODY = 8000         # الموديلات المحلية ما تتحمل تعليمات أطول


def skill_parse(text):
    """يقرأ SKILL.md: الاسم والوصف من فوق (frontmatter)، والباقي تعليمات."""
    text = text.replace("\r\n", "\n").lstrip("﻿")
    meta, body = {}, text
    m = re.match(r"^---\n(.*?)\n---\n?(.*)$", text, re.S)
    if m:
        body = m.group(2)
        for line in m.group(1).splitlines():
            mm = re.match(r"^([A-Za-z_\-]+)\s*:\s*(.*)$", line)
            if mm:
                meta[mm.group(1).lower()] = mm.group(2).strip().strip('"\'')
    name = meta.get("name") or (re.search(r"^#\s+(.+)$", body, re.M) or [None, ""])[1] or "مهارة"
    desc = meta.get("description") or next((l.strip() for l in body.splitlines() if l.strip() and not l.startswith("#")), "")
    return name.strip()[:80], desc.strip()[:400], body.strip()


def _skill_found(files, base=""):
    """من ملفات (مسار ← بايتات): كل مجلد فيه SKILL.md يصير مهارة."""
    out = []
    for path in sorted(files):
        if path.rsplit("/", 1)[-1].lower() != "skill.md":
            continue
        folder = path.rsplit("/", 1)[0] if "/" in path else ""
        if base and not (folder == base or folder.startswith(base + "/") or path == base):
            continue
        try:
            name, desc, body = skill_parse(files[path].decode("utf-8", "replace"))
        except Exception:
            continue
        pre = folder + "/" if folder else ""
        own = {k[len(pre):]: v for k, v in files.items() if k.startswith(pre) and not k.endswith("/")}
        # مهارة داخل مهارة: الملفات تروح للأقرب
        own = {k: v for k, v in own.items() if "/" not in k or not any(
            k.startswith(f + "/") for f in {x.rsplit("/", 1)[0] for x in own if x.lower().endswith("skill.md") and "/" in x})}
        scripts = sorted(k for k in own if k.lower().endswith(SKILL_SCRIPT_EXT))
        out.append({"name": name, "description": desc, "body": body, "files": own, "scripts": scripts,
                    "folder": folder, "lines": body.count("\n") + 1})
        if len(out) >= 30:
            break
    return out


def _zip_files(data, strip_top=False):
    files = {}
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        total = 0
        for i in z.infolist()[:2000]:
            if i.is_dir() or i.file_size > 2_000_000:
                continue
            name = i.filename.replace("\\", "/")
            if name.startswith("/") or ".." in name.split("/") or "__MACOSX" in name:
                continue
            if strip_top and "/" in name:
                name = name.split("/", 1)[1]
            total += i.file_size
            if total > 30_000_000:
                break
            files[name] = z.read(i)
    return files


def _http_get(url, limit=40_000_000):
    req = urllib.request.Request(url, headers={"User-Agent": "Mosaadi-Gateway", "Accept": "*/*"})
    with urllib.request.urlopen(req, timeout=60) as r:
        data = r.read(limit + 1)
    if len(data) > limit:
        raise ValueError("الملف أكبر من اللازم.")
    return data


def _github_zip(owner, repo, ref=""):
    """المستودع كملف zip: من رابط الأرشيف (ما له حد طلبات)، وإذا فشل من الـ API."""
    o, r = urllib.parse.quote(owner), urllib.parse.quote(repo)
    urls = ["https://github.com/%s/%s/archive/%s.zip" % (o, r, urllib.parse.quote(ref or "HEAD", safe="/")),
            "https://api.github.com/repos/%s/%s/zipball%s" % (o, r, ("/" + urllib.parse.quote(ref, safe="")) if ref else "")]
    err = None
    for u in urls:
        try:
            return _http_get(u)
        except urllib.error.HTTPError as e:
            err = e
    raise err


def _github_tree_files(owner, repo, ref="", sub=""):
    """للمستودعات الكبيرة (الأرشيف أكبر من الحد): نقرأ قائمة الملفات من GitHub،
    ونجيب بس مجلدات المهارات (اللي فيها SKILL.md) ملف ملف."""
    o, r = urllib.parse.quote(owner), urllib.parse.quote(repo)
    api = "https://api.github.com/repos/%s/%s" % (o, r)
    if not ref:
        ref = json.loads(_http_get(api, 2_000_000)).get("default_branch") or "main"
    tree = json.loads(_http_get("%s/git/trees/%s?recursive=1" % (api, urllib.parse.quote(ref, safe="")), 30_000_000))
    blobs = {t["path"]: t.get("size", 0) for t in tree.get("tree", []) if t.get("type") == "blob"}
    sub = sub.strip("/")
    dirs = sorted({p.rsplit("/", 1)[0] if "/" in p else "" for p in blobs
                   if p.rsplit("/", 1)[-1].lower() == "skill.md" and (not sub or p == sub or p.startswith(sub + "/"))})[:30]
    if not dirs:
        raise ValueError("ما لقيت SKILL.md في المستودع%s." % (" (القائمة ناقصة لأنه كبير مرة)" if tree.get("truncated") else ""))
    want, total = [], 0
    for path, size in sorted(blobs.items()):
        if size > 2_000_000 or "__MACOSX" in path:
            continue
        # أقرب مجلد مهارة يحتوي الملف (الملفات المرافقة بس، مو المستودع كله)
        if not any(path.startswith(d + "/") if d else "/" not in path or path.lower().endswith("skill.md") for d in dirs):
            continue
        total += size
        if total > 30_000_000 or len(want) >= 400:
            break
        want.append(path)
    from concurrent.futures import ThreadPoolExecutor

    def get(path):
        url = "https://raw.githubusercontent.com/%s/%s/%s/%s" % (o, r, urllib.parse.quote(ref, safe="/"), urllib.parse.quote(path))
        try:
            return path, _http_get(url, 2_000_000)
        except Exception:
            return path, None
    with ThreadPoolExecutor(8) as ex:
        return {p: d for p, d in ex.map(get, want) if d is not None}


def skill_from_url(url):
    """رابط GitHub (مستودع، مجلد، ملف SKILL.md، raw، gist) أو رابط مباشر لملف SKILL.md أو .skill/.zip."""
    url = url.strip()
    u = urllib.parse.urlsplit(url)
    if u.scheme not in ("http", "https"):
        raise ValueError("الرابط لازم يبدأ بـ https.")
    host = (u.hostname or "").lower()
    parts = [p for p in u.path.split("/") if p]
    if host == "github.com" and len(parts) >= 2:
        owner, repo = parts[0], parts[1].removesuffix(".git")
        ref, sub = "", ""
        if len(parts) >= 4 and parts[2] in ("tree", "blob"):
            # الفرع ممكن يكون فيه «/»: نجرّب من الأطول للأقصر لين يطلع ملف المستودع
            rest = parts[3:]
            ref, sub = rest[0], "/".join(rest[1:])
        try:
            files = _zip_files(_github_zip(owner, repo, ref), strip_top=True)
        except ValueError:
            # المستودع كبير (فيديوهات، صور…): نجيب مجلدات المهارات بس
            files = _github_tree_files(owner, repo, ref, sub[:-len("SKILL.md")].rstrip("/") if sub.lower().endswith("skill.md") else sub)
        if sub.lower().endswith("skill.md"):
            sub = sub.rsplit("/", 1)[0] if "/" in sub else ""
        elif sub and not any(k.startswith(sub + "/") for k in files):
            # الفرع فيه «/»: نزحزح الحد بين الفرع والمسار
            raise ValueError("ما لقيت المجلد في المستودع. انسخ الرابط من صفحة GitHub نفسها.")
        found = _skill_found(files, sub)
        return found, "github.com/%s/%s%s" % (owner, repo, ("/" + sub) if sub else "")
    if host == "raw.githubusercontent.com" and len(parts) >= 4:
        owner, repo, ref = parts[0], parts[1], parts[2]
        path = "/".join(parts[3:])
        folder = path.rsplit("/", 1)[0] if "/" in path else ""
        if path.lower().endswith("skill.md"):
            # نجيب المجلد كامل عشان الملفات المرافقة
            try:
                files = _zip_files(_github_zip(owner, repo, ref), strip_top=True)
                found = _skill_found(files, folder)
                if found:
                    return found, "github.com/%s/%s/%s" % (owner, repo, folder)
            except Exception:
                pass
    if host == "gist.github.com" and len(parts) >= 2:
        gid = parts[-1]
        g = json.loads(_http_get("https://api.github.com/gists/%s" % gid))
        files = {k: (v.get("content") or "").encode() for k, v in g.get("files", {}).items()}
        md = next((k for k in files if k.lower() == "skill.md"), None) or next((k for k in files if k.lower().endswith(".md")), None)
        if not md:
            raise ValueError("الـ gist ما فيه SKILL.md.")
        files["SKILL.md"] = files.pop(md)
        return _skill_found(files), "gist.github.com/%s" % gid
    data = _http_get(url)
    if data[:2] == b"PK":
        return _skill_found(_zip_files(data)), host + u.path
    return _skill_found({"SKILL.md": data}), host + u.path


def skill_slug(name):
    base = re.sub(r"[^a-z0-9\-]+", "-", name.lower()).strip("-")[:40]
    return base or "skill-" + secrets.token_hex(3)


def skills_all():
    return load(SKILLS_FILE, [])


def skill_install(found, source, audience, by):
    lst = skills_all()
    existing = next((x for x in lst if x["name"] == found["name"] or (source and x.get("source") == source
                                                                     and x.get("folder") == found.get("folder"))), None)
    sid = existing["id"] if existing else skill_slug(found["name"])
    while not existing and any(x["id"] == sid for x in lst):
        sid = skill_slug(found["name"]) + "-" + secrets.token_hex(2)
    folder = os.path.join(SKILLS_DIR, sid)
    if os.path.isdir(folder):
        shutil.rmtree(folder)
    for rel, data in found["files"].items():
        dest = os.path.realpath(os.path.join(folder, rel))
        if not dest.startswith(os.path.realpath(folder) + os.sep):
            continue
        os.makedirs(os.path.dirname(dest), exist_ok=True)
        with open(dest, "wb") as f:
            f.write(data)
        os.chmod(dest, 0o600)     # ولا ملف قابل للتشغيل
    if not found["files"]:
        os.makedirs(folder, exist_ok=True)
        with open(os.path.join(folder, "SKILL.md"), "w") as f:
            f.write(found["body"])
    rec = {"id": sid, "name": found["name"], "description": found["description"], "enabled": True,
           "audience": audience if audience in ("all", "owner") else "owner", "source": source or "",
           "folder": found.get("folder", ""), "scripts": found["scripts"], "lines": found["lines"],
           "installed": int(time.time()), "by": by,
           "hash": hashlib.sha256(found["body"].encode()).hexdigest()[:16]}
    if existing:
        rec["enabled"] = existing.get("enabled", True)
        lst = [rec if x["id"] == sid else x for x in lst]
    else:
        lst.append(rec)
    save(SKILLS_FILE, lst)
    return rec


def skill_body(sid):
    try:
        with open(os.path.join(SKILLS_DIR, sid, "SKILL.md"), encoding="utf-8", errors="replace") as f:
            return skill_parse(f.read())[2]
    except OSError:
        return ""


_AR_NORM = str.maketrans({"أ": "ا", "إ": "ا", "آ": "ا", "ى": "ي", "ة": "ه", "ؤ": "و", "ئ": "ي"})
_SKILL_STOP = {"لما", "اذا", "عشان", "على", "في", "من", "الى", "او", "مع", "عن", "هذا", "هذي", "تطلب", "تسال", "يطلب",
               "when", "the", "and", "for", "with", "user", "asks", "use", "this", "that", "you", "your", "skill"}


def _skill_words(t):
    t = re.sub(r"[ً-ْـ]", "", (t or "").lower()).translate(_AR_NORM)
    out = set()
    for w in re.findall(r"[\w]+", t):
        if len(w) < 3 or w in _SKILL_STOP:
            continue
        if w.startswith("ال") and len(w) > 4:
            w = w[2:]
        out.add(w)
    return out


def skill_pick(u, text):
    """المهارة المناسبة للرسالة: لو ذكرت اسمها، أو كلمات وصفها موجودة في رسالتك."""
    if not text:
        return None
    owner = u.get("role") == "owner"
    cands = [x for x in skills_all() if x.get("enabled") and (owner or x.get("audience") == "all")]
    if not cands:
        return None
    low = text.lower()
    words = _skill_words(text)
    best, score = None, 0
    for sk in cands:
        if sk["name"].lower() in low or ("/" + sk["id"]) in low:
            return sk
        kw = _skill_words(sk["name"] + " " + sk["description"])
        matched = [w for w in kw if any(w in x or x in w for x in words if len(x) >= 3)]
        # كلمتين تطابق، أو كلمة وحدة طويلة ومميزة (مثل «فاتورة»)
        hit = len(matched) + (0.5 if any(len(w) >= 5 for w in matched) else 0)
        if hit > score:
            best, score = sk, hit
    return best if score >= 1.5 else None


def skill_apply(u, req):
    """يضيف تعليمات المهارة لرسالة النظام. يرجّع المهارة اللي استخدمها (أو None)."""
    msgs = req.get("messages") or []
    last = next((m for m in reversed(msgs) if m.get("role") == "user"), None)
    content = last.get("content") if last else ""
    if isinstance(content, list):
        content = " ".join(c.get("text", "") for c in content if isinstance(c, dict))
    sk = skill_pick(u, content if isinstance(content, str) else "")
    if not sk:
        return None
    body = skill_body(sk["id"])[:SKILL_MAX_BODY]
    if not body:
        return None
    note = ("\n\n## مهارة: %s\nاتبع هذي التعليمات في ردك. لو فيها أوامر تشغيل سكربتات، لا تقول إنك شغّلتها؛ "
            "اكتب الأمر بس والمستخدم يقرر.\n\n%s" % (sk["name"], body))
    if "system" in req and isinstance(req.get("system"), str):        # Claude
        req["system"] = (req["system"] or "") + note
    elif "system" in req and isinstance(req.get("system"), list):
        req["system"].append({"type": "text", "text": note})
    elif msgs and msgs[0].get("role") == "system":
        msgs[0]["content"] = (msgs[0].get("content") or "") + note
    elif "max_tokens" in req and "messages" in req:                   # Claude بدون system
        req["system"] = note.strip()
    else:
        msgs.insert(0, {"role": "system", "content": note.strip()})
    return sk


def skill_public(x, owner):
    out = {k: x.get(k) for k in ("id", "name", "description", "enabled", "audience", "source", "scripts", "lines", "installed")}
    if not owner:
        out.pop("source", None)
    return out



def run_backup(uid, t):
    servers = {x["id"]: x for x in load(CONFIG, {}).get("servers", [])}
    lst = t.get("backups")
    if lst is None and t.get("backup_server"):   # مهمة من 1.25 ما انعدّلت
        lst = [clean_backup({"server": t["backup_server"], "path": t.get("backup_path"), "hours": t.get("backup_hours", 26)})]
    targets = [b for b in (lst or []) if b and b.get("server") in servers and b.get("path")]
    last_path = _mem_file(uid, "backup-last")
    prev = load(last_path, {})
    prev_items = {"%s|%s" % (i.get("server"), i.get("path")): i for i in prev.get("items", [])}
    now = int(time.time())
    if not targets:
        text = "⚠️ أضف سيرفر ومجلد النسخ من «عدّل»."
        save(last_path, {"at": now, "ok": False, "summary": "مو مضبوط", "items": []})
        _task_runs_add(uid, t, {"at": now, "text": text, "sources": []})
        _task_done(uid, t, text)
        return {"text": text}
    results = []
    for i, b in enumerate(targets):
        sv = servers[b["server"]]
        r = check_backup(sv, b["path"], b["hours"], prev_items.get("%s|%s" % (sv["name"], b["path"])))
        r["index"] = (lst or []).index(b) if b in (lst or []) else i   # مكانها في قائمة المهمة نفسها
        if not r["ok"] and r.get("summary", "").startswith("ما لقيت"):
            sug = backup_path_suggest(sv, b["path"])
            if sug:
                r["suggest"] = sug
        results.append(r)
    ok = all(r["ok"] for r in results)
    multi = len(results) > 1
    lines = [("✓ " if r["ok"] else "⚠️ ") + r["server"] + (" (%s)" % r["path"] if multi and sum(x["server"] == r["server"] for x in results) > 1 else "")
             + ": " + r["summary"] for r in results]
    text = "\n".join(lines)
    bad = [r for r in results if not r["ok"]]
    summary = ("كلها سليمة (%d)" % len(results) if multi else results[0]["summary"]) if ok else \
        "، ".join("%s: %s" % (r["server"], r["summary"]) for r in bad)
    save(last_path, {"at": now, "ok": ok, "summary": summary, "items": results})
    items = [{"type": "backup", "title": r["server"], "sub": r["summary"], "warn": not r["ok"]} for r in results]
    cards = [{"type": "backup", "title": r["server"], "sub": r["summary"], "warn": not r["ok"], "path": r["path"],
              "index": r["index"], "suggest": r.get("suggest")} for r in results]
    n_ok = sum(1 for r in results if r["ok"])
    head = {"level": "ok" if ok else "warn",
            "text": ("كلها سليمة (%d)" % n_ok) if ok else
                    ("%d سليمة، و%s تحتاج انتباه" % (n_ok, "وحدة" if len(bad) == 1 else str(len(bad))) if n_ok else
                     ("تحتاج انتباه" if len(bad) == 1 else "%d تحتاج انتباه" % len(bad)))}
    _task_runs_add(uid, t, {"at": now, "text": text, "sources": [], "items": items, "head": head, "cards": cards})
    _task_done(uid, t, text)
    if bad or not t.get("last_run"):
        send_push(uid, t.get("title") or "النسخ الاحتياطي",
                  (("⚠️ " + summary) if bad else "✓ " + summary)[:180], {"open": "task", "task": t["id"]})
    return {"text": text}


# ── ٧. اقرأها بعدين ──
def readlater_add(uid, item):
    path = _mem_file(uid, "readlater")
    lst = load(path, [])
    url = str(item.get("url", ""))[:500]
    lst = [x for x in lst if not url or x.get("url") != url]
    lst.append({"at": int(time.time()), "url": url, "title": _norm(item.get("title", ""))[:160],
                "text": str(item.get("text", ""))[:12000]})
    save(path, lst[-50:])
    u = find_user_by_id(uid)
    if not any(t.get("kind") == "readlater" for t in u.get("tasks", [])):
        auto_set(uid, "readlater", True)
    return len(lst[-50:])


def public_url_ok(url):
    """الرابط لازم يكون لموقع عام: نمنع localhost والشبكة الداخلية وTailscale (عشان ما توصل للـ NAS والراوتر)."""
    try:
        u = urllib.parse.urlsplit(url)
        if u.scheme not in ("http", "https") or not u.hostname:
            return False
        infos = socket.getaddrinfo(u.hostname, u.port or (443 if u.scheme == "https" else 80), proto=socket.IPPROTO_TCP)
    except (ValueError, OSError):
        return False
    for info in infos:
        ip = ipaddress.ip_address(info[4][0].split("%")[0])
        if getattr(ip, "ipv4_mapped", None):
            ip = ip.ipv4_mapped
        if (ip.is_private or ip.is_loopback or ip.is_link_local or ip.is_reserved or ip.is_multicast
                or ip.is_unspecified or ip in ipaddress.ip_network("100.64.0.0/10")):
            return False
    return True


class _PublicRedirects(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        if not public_url_ok(newurl):
            raise urllib.error.URLError("redirect to a private address")
        return super().redirect_request(req, fp, code, msg, headers, newurl)


_PUBLIC_OPENER = urllib.request.build_opener(_PublicRedirects)


def page_text(url, limit=9000):
    """نص صفحة ويب تقريبي (بدون HTML). مواقع عامة بس، حتى بعد التحويلات."""
    if not public_url_ok(url):
        raise ValueError("الرابط لموقع داخلي، ما أفتحه.")
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 14_0) AppleWebKit/605.1.15 "
                                                             "(KHTML, like Gecko) Version/17.0 Safari/605.1.15",
                                               "Accept-Language": "ar,en;q=0.8"})
    with _PUBLIC_OPENER.open(req, timeout=20) as r:
        html = r.read(3_000_000).decode("utf-8", "replace")
    title = htmllib.unescape((re.search(r"(?is)<title[^>]*>(.*?)</title>", html) or [None, ""])[1]).strip()
    body = re.sub(r"(?is)<(script|style|noscript|svg|nav|footer|header)[^>]*>.*?</\1>", " ", html)
    body = re.sub(r"(?i)<br\s*/?>|</p>|</h\d>|</li>|</div>", "\n", body)
    body = htmllib.unescape(re.sub(r"<[^>]+>", " ", body))
    body = re.sub(r"[ \t\u00a0]+", " ", body)
    body = re.sub(r"\s*\n\s*", "\n", body).strip()
    return title[:160], ("" if len(body) < 200 else body[:limit])


def readlater_text(url):
    """للحاجات اللي انحفظت من الأندرويد بالرابط بس: الماك يقرأها بنفسه (تغريدة، والمقال اللي فيها، أو صفحة)."""
    m = re.search(r"(?:x|twitter)\.com/.+/status(?:es)?/(\d+)", url)
    if m:
        req = urllib.request.Request("https://api.fxtwitter.com/status/" + m.group(1), headers={"User-Agent": "Mosaadi"})
        with urllib.request.urlopen(req, timeout=20) as r:
            tw = json.loads(r.read()).get("tweet") or {}
        art = tw.get("article") or {}
        blocks = ((art.get("content") or {}).get("blocks") or [])
        text = "\n".join(b.get("text", "") for b in blocks if b.get("text")) or tw.get("text", "")
        title = art.get("title") or "تغريدة من %s" % ((tw.get("author") or {}).get("name") or "X")
        if (tw.get("quote") or {}).get("text"):
            text += "\n\nمقتبس: " + tw["quote"]["text"]
        links = [l for l in re.findall(r"https?://[^\s\"'<>)\]\\]+", json.dumps({k: v for k, v in tw.items() if k not in ("author", "media", "quote", "url", "article")}).replace("\\/", "/"))
                 if not re.search(r"(x|twitter|twimg|fxtwitter|fixupx)\.com", l)]
        if links and not art:
            try:
                _, more = page_text(links[0], 7000)
                if more:
                    text += "\n\nمحتوى الرابط اللي في التغريدة:\n" + more
            except Exception:
                pass
        return title, text[:12000]
    return page_text(url, 12000)


def run_readlater(uid, t):
    u = find_user_by_id(uid)
    path = _mem_file(uid, "readlater")
    lst = load(path, [])
    if not lst:
        _task_done(uid, t)
        return {"text": ""}
    model = pick_local_model(t.get("model") or u.get("last_model", ""))
    out = []
    for x in lst:
        if not x.get("text") and x.get("url", "").startswith("http"):
            try:
                title, txt = readlater_text(x["url"])
                x["text"] = txt
                x["title"] = x.get("title") or title
            except Exception:
                pass
        s = ""
        if model and x.get("text"):
            try:
                s = ollama_once(model, "لخّص هذا في سطرين بالعامية السعودية، بدون مقدمات:\n\n" + x["text"][:9000],
                                timeout=300, predict=300).strip()
            except Exception:
                s = ""
        title = x.get("title") or x.get("url") or "رابط"
        out.append("- **%s**: %s%s" % (title, _norm(s)[:400] or "ما قدرت ألخصه",
                                       (" ([الرابط](%s))" % x["url"]) if x.get("url", "").startswith("http") else ""))
    text = "**ملخص الليلة (%d)**\n" % len(lst) + "\n".join(out)
    save(path, [])
    _task_runs_add(uid, t, {"at": int(time.time()), "text": text,
                            "sources": [{"title": x.get("title") or x["url"], "url": x["url"]} for x in lst if x.get("url", "").startswith("http")]})
    _task_done(uid, t, text)
    send_push(uid, "اقرأها بعدين", "ملخص الليلة جاهز (%d)" % len(lst), {"open": "task", "task": t["id"]})
    return {"text": text}


# ── ٥ و٦ و٨: الفواتير والشحنات والحجوزات من الإيميل ──
EXTRACT_CUES = re.compile(r"(فاتور|سداد|اشتراك|تجديد|invoice|bill|receipt|payment|subscription|renew|"
                          r"شحن|توصيل|طلبك|طلب رقم|shipped|shipping|delivery|deliver|tracking|order|"
                          r"حجز|رحلة|تذكرة|موعد|booking|reservation|itinerary|e-?ticket|flight|check-?in|appointment|confirm)", re.I)

EXTRACT_PROMPT = """من هذي الإيميلات طلّع الفواتير والشحنات والحجوزات المؤكدة بس. اليوم {today}.
- bill: فاتورة أو تجديد اشتراك عليه دفع: vendor، amount (رقم)، currency، due (YYYY-MM-DD لو مذكور)
- shipment: طلب أو شحنة: vendor (المتجر)، carrier (شركة الشحن)، tracking، status (كلمة أو كلمتين بالعامية: انشحنت / في الطريق / خرجت للتوصيل / وصلت / تأخرت)، eta (YYYY-MM-DD لو مذكور)
- booking: حجز مؤكد: type (flight / train / hotel / restaurant / appointment / event / taxi / car)، title (قصير مثل «الرياض ← جدة» أو «فندق في جدة» أو «تاكسي من المطار»)، start (YYYY-MM-DDTHH:MM بالتوقيت المحلي؛ للفندق وقت الدخول)، end (للفندق وقت الخروج، وللسيارة وقت التسليم)، location (اسم المكان أو العنوان؛ للطيران والقطار محطة الانطلاق؛ للتاكسي مكان الركوب)، city (مدينة الحجز؛ للطيران والقطار مدينة الوصول)، flight (رقم الرحلة مثل SV1020)، international (true لو رحلة دولية)، ref (رقم الحجز)، details (قصير: المقعد، العربة، نوع الغرفة، عدد الأشخاص، شركة التاكسي)
تجاهل الإعلانات والعروض والإيميلات اللي مو فيها شي من هذي.

الإيميلات:
{emails}

رد بـ JSON بس:
{"items": [{"i": 1, "kind": "bill", "vendor": "...", "amount": 0, "currency": "SAR", "due": ""}]}"""


def _key(*parts):
    return hashlib.sha1("|".join(str(p).strip().lower() for p in parts).encode()).hexdigest()[:12]


def _parse_local(v):
    try:
        return datetime.datetime.strptime(str(v)[:16], "%Y-%m-%dT%H:%M")
    except ValueError:
        try:
            return datetime.datetime.strptime(str(v)[:10], "%Y-%m-%d")
        except ValueError:
            return None


def email_extras(uid, t, emails, model, force=False):
    """يرجع (أسطر للملخص، عناصر للتطبيق، الجديد بس: للتنبيه السريع)."""
    flags = {k: t.get(k, False) for k in EMAIL_FLAGS}
    if not any(flags.values()) or not emails or not model:
        return [], [], []
    cand = [(i, e) for i, e in enumerate(emails) if force or EXTRACT_CUES.search(e["subject"] + " " + e["body"][:600])][:25]
    if not cand:
        return [], [], []
    if flags.get("shipments"):
        for _, e in cand:
            if e.get("rid") and re.search(r"(شحن|توصيل|طلب|ship|deliver|track|order)", e["subject"] + e["body"][:400], re.I):
                try:
                    links = emlx_links(e.get("mroot"), e.get("mbox"), e["rid"])
                except Exception:
                    links = []
                num, link = tracking_from_links(links)
                if not num and link:
                    # رابط تحويل (مثل زر iHerb): نتبعه ونطلّع رقم شركة الشحن
                    num, link = resolve_track_link(link)
                if num:
                    e["body"] = "رقم التتبع (من رابط التتبع): %s\n%s" % (num, e["body"])
                if link:
                    e["track_link"] = link
    listing = "\n\n".join("%d. من: %s\nالعنوان: %s\n%s" % (n + 1, e["from"], e["subject"], e["body"][:900])
                          for n, (_, e) in enumerate(cand))
    try:
        out = ask_json(model, EXTRACT_PROMPT.replace("{today}", datetime.date.today().isoformat())
                       .replace("{emails}", listing[:26000]), timeout=900)
    except Exception:
        return [], [], []
    lines, items, news = [], [], []
    u = find_user_by_id(uid)
    seen = set(u.get("auto_keys", []))
    new_keys, new_tasks = [], []
    ships_path, books_path = _mem_file(uid, "shipments"), _mem_file(uid, "bookings")
    ships, books = load(ships_path, []), load(books_path, [])
    today = datetime.date.today()
    for x in out.get("items") or []:
        if not isinstance(x, dict):
            continue
        kind = x.get("kind")
        if kind == "bill" and flags["bills"]:
            vendor = _norm(x.get("vendor", ""))[:60]
            due = _parse_local(x.get("due", ""))
            amount = x.get("amount") or ""
            cur = {"SAR": "ريال", "ر.س": "ريال", "USD": "$"}.get(str(x.get("currency", "")).upper(), str(x.get("currency", "")))
            label = "فاتورة %s%s" % (vendor, (" · %s %s" % (amount, cur)).rstrip() if amount else "")
            sub = ("آخر موعد %s" % due.strftime("%Y-%m-%d")) if due else ""
            k = _key("bill", vendor, amount, x.get("due", ""))
            if due and due.date() >= today and k not in seen:
                remind = max(datetime.datetime.combine(due.date() - datetime.timedelta(days=2), datetime.time(9, 0)),
                             datetime.datetime.now() + datetime.timedelta(minutes=5))
                new_tasks.append(clean_task({"kind": "reminder", "title": label[:80], "prompt": "%s · %s" % (label, sub),
                                             "repeat": "once", "date": remind.strftime("%Y-%m-%d"),
                                             "time": remind.strftime("%H:%M")}))
                sub += " · بذكّرك %s" % remind.strftime("%m-%d")
                new_keys.append(k)
                news.append("🧾 %s · %s" % (label, sub))
            lines.append("- 🧾 %s%s" % (label, (" · " + sub) if sub else ""))
            items.append({"type": "bill", "title": label, "sub": sub,
                          "date": due.strftime("%Y-%m-%dT09:00") if due else ""})
        elif kind == "shipment" and flags["shipments"]:
            vendor, carrier = _norm(x.get("vendor", ""))[:40], _norm(x.get("carrier", ""))[:30]
            tracking = re.sub(r"\s", "", str(x.get("tracking", "")))[:40]
            status = ship_status(_norm(x.get("status", "")))
            # رقم الطلب مو رقم تتبع (مثل 980974448-0): المفتاح من المتجر ورقم الطلب، والتتبع يجي من الرابط
            if tracking and not t17_plausible(tracking, True):
                tracking = ""
            k = _key("ship", tracking or vendor)
            old = next((s for s in ships if s["key"] == k), None)
            if old is None:
                old = {"key": k, "vendor": vendor, "carrier": carrier, "tracking": tracking, "status": "", "created": int(time.time())}
                ships.append(old)
            if old.get("source") == "17track":
                status = ""   # شركة الشحن أدق من الإيميل
            src_email = cand[x["i"] - 1][1] if isinstance(x.get("i"), int) and 0 < x["i"] <= len(cand) else {}
            if not tracking:
                tracking = re.sub(r"^.*?:\s*", "", (re.search(r"رقم التتبع \(من رابط التتبع\): (\S+)", src_email.get("body", "")) or [None, ""])[1])
            if src_email.get("track_link") and not old.get("link"):
                old["link"] = src_email["track_link"][:400]
            if tracking and (not old.get("tracking") or not t17_plausible(old["tracking"], True)):
                old["tracking"] = tracking
            changed = status and status != old.get("status")
            old.update(status=status or old.get("status", ""), updated=int(time.time()),
                       eta=str(x.get("eta", ""))[:10] or old.get("eta", ""), carrier=carrier or old.get("carrier", ""))
            if status == "وصلت":
                old.setdefault("delivered", int(time.time()))   # أول مرة وصلت، ما يتجدد كل ما انقرى الإيميل
                ship_close_twin(ships, old, int(time.time()))
            title = "شحنة %s%s" % (vendor or "", (" · " + carrier) if carrier else "")
            if changed:
                lines.append("- 📦 %s: %s" % (title, status))
                news.append("📦 %s: %s" % (title, status))
            items.append({"type": "shipment", "title": title, "sub": old["status"] + ((" · " + old["eta"]) if old.get("eta") else "")})
        elif kind == "booking" and flags["bookings"]:
            start = _parse_local(x.get("start", ""))
            if not start or start < datetime.datetime.now() - datetime.timedelta(hours=1):
                continue
            btype = x.get("type") if x.get("type") in BOOKING_TYPES else "event"
            flight = re.sub(r"[^A-Z0-9]", "", str(x.get("flight", "")).upper())[:8]
            k = _key("book", btype, flight or x.get("title", ""), start.strftime("%Y-%m-%dT%H:%M"))
            title = _norm(x.get("title", ""))[:80] or {"flight": "رحلة", "hotel": "فندق", "train": "قطار", "taxi": "تاكسي",
                                                        "car": "سيارة"}.get(btype, "موعد")
            if flight and flight not in title:
                title = "%s %s" % (flight, title)
            if not any(b["key"] == k for b in books):
                b = {"id": secrets.token_hex(4), "key": k, "type": btype, "title": title,
                     "start": start.strftime("%Y-%m-%dT%H:%M"), "end": str(x.get("end", ""))[:16],
                     "location": _norm(x.get("location", ""))[:160], "flight": flight,
                     "international": bool(x.get("international")), "created": int(time.time()),
                     "city": _norm(x.get("city", ""))[:40], "ref": _norm(str(x.get("ref", "")))[:30],
                     "details": _norm(x.get("details", ""))[:80]}
                if btype == "flight" and flight and load(CONFIG, {}).get("aeroapi_key") and \
                        not any(tk.get("kind") == "flight" and tk.get("flight") == flight and tk.get("date") == start.strftime("%Y-%m-%d")
                                for tk in u.get("tasks", [])):
                    ft = clean_task({"kind": "flight", "flight": flight, "date": start.strftime("%Y-%m-%d")})
                    new_tasks.append(ft)
                    b["flight_task"] = ft["id"]
                books.append(b)
                lines.append("- %s حجز جديد: %s · %s" % ("✈️" if btype == "flight" else "📅", title, start.strftime("%m-%d %H:%M")))
                news.append("%s حجز جديد: %s · %s" % (BOOKING_EMOJI.get(btype, "📅"), title, start.strftime("%m-%d %H:%M")))
            items.append({"type": "booking", "title": title, "sub": start.strftime("%Y-%m-%d %H:%M"),
                          "date": start.strftime("%Y-%m-%dT%H:%M"), "location": _norm(x.get("location", ""))[:160]})
    now = time.time()
    ships = [s for s in ships if not (s.get("delivered") and now - s["delivered"] > 3 * 86400) and now - s.get("updated", now) < 30 * 86400]
    save(ships_path, ships[-40:])
    save(books_path, books[-40:])
    if load(CONFIG, {}).get("track17_key") and any(x.get("tracking") and not x.get("t17") for x in ships):
        threading.Thread(target=t17_tick, args=(uid,), daemon=True).start()
    if new_keys or new_tasks:
        def put(x):
            x["auto_keys"] = (x.get("auto_keys", []) + new_keys)[-300:]
            ts = x.setdefault("tasks", [])
            for nt in new_tasks:
                if len(ts) < TASKS_MAX:
                    ts.insert(0, nt)
        update_user(uid, put)
    return lines, items, news


# ── المصروف: يقرأ رسايل البنوك (SMS من تطبيق الرسائل في الماك) وإيميلاتها، ويحسب صرف الشهر ──
# - للمالك بس. العمليات في spend.json (600) على الماك، وما تطلع لأحد من العائلة.
# - يقرأ بس: ما يدفع ولا يحوّل ولا يرد على البنك.
# - الرسايل: ~/Library/Messages/chat.db (يحتاج «إعادة توجيه الرسائل النصية» من الآيفون للماك، و«الوصول الكامل للقرص» لبايثون البوابة).
SPEND_CUES = re.compile(r"(صرفت|صرفي|مصروف|مصاريف|مصروفات|كم دفعت|وش دفعت|ميزانيت|ميزانية|اشتراك|تجديد|يتجدد|انخصم|spent|spending|expenses|subscription|renewal)", re.I)
# «وين شحنتي؟»: الشحنات الماشية للمحادثة
SHIP_ASK = re.compile(r"(شحنت|شحنات|الشحنة|طلبي|طلباتي|الطرد|طرودي|وين طلب|متى يوصل|تتبع|shipment|parcel|package|tracking)", re.I)
SPEND_CATS = ["مطاعم وتوصيل", "مقاهي", "بقالة", "بنزين", "اشتراكات", "تسوّق", "فواتير", "سفر", "صحة", "ترفيه", "ثاني"]
SPEND_COUNTED = ("purchase", "bill", "withdrawal")
BANKS = [
    # (الرمز، الاسم، نمط اسم مرسل الـ SMS، دومين الإيميل)
    ("amex", "American Express", r"amex|american ?express", "americanexpress"),
    ("alinmapay", "الإنماء باي", r"alinma ?pay", "alinmapay"),
    ("alinma", "الإنماء", r"alinma|inma", "alinma"),
    ("rajhi", "الراجحي", r"rajhi", "alrajhi"),
    ("bilad", "البلاد", r"bilad", "bankalbilad"),
    ("saib", "SAIB", r"saib|^sib$|^sib[ _-]", "saib.com"),
    ("sab", "SAB", r"^sabb?$|^sab[ _-]|sabb", "sab.com"),
    ("snb", "الأهلي", r"snb|ahli|ncb", "alahli"),
    ("bsf", "الفرنسي", r"bsf|fransi", "alfransi"),
    ("stcbank", "STC Bank", r"stc ?bank|stc ?pay", "stcbank"),
    ("barq", "برق", r"barq", "barq"),
    ("d360", "D360", r"d360|d 360", "d360.com"),
    ("paypal", "PayPal", r"paypal", "paypal"),   # إيصالات PayPal بالإيميل (service@paypal.com …)
]
FX = {"SAR": 1.0, "USD": 3.75, "EUR": 4.1, "GBP": 4.8, "AED": 1.02, "KWD": 12.2, "BHD": 9.95, "QAR": 1.03, "OMR": 9.75,
      "EGP": 0.076, "TRY": 0.11, "JPY": 0.025}
_SPEND_LOCK = threading.Lock()
MSG_DB = os.path.expanduser("~/Library/Messages/chat.db")


def spend_file(uid):
    return _mem_file(uid, "spend")


def spend_merchant_key(m):
    """اسم المحل بدون الزوائد: «www ananinja com» و«ananinja» و«SA /ANANINJA» كلها «ananinja»."""
    t = (m or "").lower()
    t = re.sub(r"^\s*(sa|ksa)\s*/\s*", " ", t)
    t = re.sub(r"\b(www|com|net|sa|co|llc|ltd|inc|est|store|app)\b", " ", t)
    t = re.sub(r"[\d*#./\\|_:,-]+", " ", t)
    t = re.sub(r"\s+", " ", t).strip()
    return t[:40]


def spend_same_merchant(a, b):
    """نفس المحل حتى لو البنك قصّ الاسم: «da no» و«da no nna»."""
    if not a or not b:
        return False
    return a == b or (min(len(a), len(b)) >= 5 and (a.startswith(b) or b.startswith(a)))


def spend_rule_for(rules, key):
    if key in rules:
        return rules[key]
    for k, c in rules.items():
        if spend_same_merchant(k, key):
            return c
    return None


def spend_load(uid):
    d = load(spend_file(uid), {})
    d.setdefault("tx", {})
    # عروض انحسبت عمليات قبل (رسايل وإيميلات دعاية): نشيلها
    for k in [k for k, t in d["tx"].items() if spend_is_promo(t.get("text", "") + " " + t.get("subject", ""))]:
        d["tx"].pop(k, None)
    for t in d["tx"].values():
        # PayPal بفاصلة عشرية: «$45,86» انقرت 4586 دولار
        if t.get("bank") == "paypal" and t.get("currency") != "SAR" and t.get("approx"):
            ps = spend_paypal_sar(t.get("text", ""))
            mt = re.search(r"Total\s*:?\s*\$?\s*(\d[\d.,]*)", t.get("text", ""), re.I)
            if mt and _num(mt.group(1)):
                t["amount"] = round(_num(mt.group(1)), 2)
            if ps:
                t["sar"], t["approx"] = round(ps, 2), False
            elif mt:
                t["sar"] = round(t["amount"] * FX.get(t.get("currency", "USD"), 1.0), 2)
        # عملة أجنبية انحسبت ريال (USD 23 صارت 23 ريال)
        fx = spend_fx_pair(t.get("text", ""))
        if fx and (t.get("currency") != fx[0] or abs(t.get("sar", 0) - fx[2]) > 0.01):
            t["currency"], t["amount"], t["sar"], t["approx"] = fx[0], round(fx[1], 2), round(fx[2], 2), False
        # شحن محفظة انحسب مصروف قبل
        if t.get("type") in SPEND_COUNTED and spend_is_topup(t):
            t["type"] = "topup"
        # «اشتراكات» على شي مو اشتراك (وأنت ما صنّفته بنفسك)
        if t.get("category") == "اشتراكات" and not t.get("cat_user") and not KNOWN_SUBS.search(t.get("merchant", "")):
            t["category"] = cat_hint(t.get("merchant", ""), t.get("text", ""))
    # تصنيف «مقاهي» الجديد: القهوة اللي انحسبت مطاعم تلقائي تنتقل له (اللي صنّفته بنفسك ما يتغير)
    for t in d["tx"].values():
        if t.get("category") == "مطاعم وتوصيل" and not t.get("cat_user") and cat_hint(t.get("merchant", ""), t.get("text", "")) == "مقاهي":
            t["category"] = "مقاهي"
    spend_paypal_twins(d)   # PayPal + خصم البنك = عملية وحدة
    # صنّفت محل بنفسك: كل عملياته (القديمة والجاية) تاخذ نفس التصنيف
    rules = d.setdefault("cat_rules", {})
    if rules:
        for t in d["tx"].values():
            c = spend_rule_for(rules, spend_merchant_key(t.get("merchant", "")))
            if c and c in SPEND_CATS and t.get("category") != c and not t.get("cat_one"):
                t["category"] = c
    d.setdefault("cards", {})
    d.setdefault("sms_row", 0)
    d.setdefault("mail_at", 0)
    d.setdefault("settings", {})
    st = d["settings"]
    st.setdefault("enabled", True)
    st.setdefault("sms", True)
    st.setdefault("mail", True)
    st.setdefault("budget", 0)
    st.setdefault("big", 1000)
    st.setdefault("subs", True)
    st.setdefault("weekly", True)
    st.setdefault("each", True)      # إشعار مع كل عملية (من رسايل الجوال)
    st.setdefault("extra_senders", [])
    st.setdefault("limits", {})      # حد لكل فئة: {"مطاعم وتوصيل": 2000}
    st.setdefault("renew", True)     # تنبيه قبل تجديد الاشتراك بـ ٣ أيام
    st.setdefault("alert_dupe", True)  # عملية مكررة
    st.setdefault("alert_fx", True)    # رسوم عملة أجنبية
    d.setdefault("sent", {})
    d.setdefault("status", {})
    return d


def bank_of(sender):
    s = (sender or "").strip().lower()
    for code, name, pat, dom in BANKS:
        if re.search(pat, s) or (dom and dom in s):
            return code, name
    return None, None


def _ab_text(blob):
    """نص الرسالة من attributedBody (لما عمود text فاضي في الماك الجديد)."""
    try:
        b = bytes(blob).split(b"NSString", 1)[1][5:]
        if b[0] == 0x81:
            n = int.from_bytes(b[1:3], "little")
            b = b[3:3 + n]
        else:
            b = b[1:1 + b[0]]
        return b.decode("utf-8", "ignore")
    except Exception:
        return ""


def python_app_path():
    """البرنامج اللي الماك يعطيه الصلاحية. لو البوابة تشتغل من MosaadiGateway فهو هو (يبقى مع تحديث بايثون)،
    وإلا Python.app داخل الـ framework (مو bin/python3)."""
    launcher = os.path.join(HOME, "MosaadiGateway")
    if os.path.exists(launcher):
        return launcher
    # realpath: المسار الحقيقي في Cellar، مو اختصار opt (الماك يقارن بالمسار الحقيقي)
    app = os.path.realpath(os.path.join(sys.base_prefix, "Resources", "Python.app"))
    return app if os.path.isdir(app) else os.path.realpath(sys.executable)


def sms_fetch(after_row, since_ts, extra):
    """رسايل البنوك الجديدة من تطبيق الرسائل (قراءة بس)."""
    import sqlite3
    import tempfile
    if not os.path.exists(MSG_DB):
        raise MailError("ما لقيت رسايل في الماك. في الآيفون: الإعدادات ← الرسائل ← إعادة توجيه الرسائل النصية، وفعّل الماك.")
    tmp = tempfile.mkdtemp(prefix="sms-", dir=HOME)
    try:
        # copyfile (مو copy2): نسخ الصلاحيات والعلامات من مجلد الرسائل يطلّع PermissionError حتى لو القراءة مسموحة
        try:
            for ext in ("", "-wal", "-shm"):
                if os.path.exists(MSG_DB + ext):
                    shutil.copyfile(MSG_DB + ext, os.path.join(tmp, "chat" + ext))
        except PermissionError as e:
            sys.stderr.write("sms copy: %s\n" % e)
            raise MailError("البوابة ما تقدر تقرأ الرسائل. في الماك: إعدادات النظام ← الخصوصية والأمن ← الوصول الكامل للقرص، "
                            "اضغط + وأضف «%s»، وبعدين أعد تشغيل البوابة." % python_app_path())
        con = sqlite3.connect(os.path.join(tmp, "chat"), timeout=10)
        rows = con.execute(
            "SELECT m.ROWID, m.text, m.attributedBody, m.date, h.id FROM message m LEFT JOIN handle h ON h.ROWID = m.handle_id "
            "WHERE m.is_from_me = 0 AND m.ROWID > ? AND m.date > ? ORDER BY m.ROWID LIMIT 5000",
            (int(after_row), int(max(since_ts - 978307200, 0) * 1e9))).fetchall()
        con.close()
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    out, last = [], after_row
    for rid, text, ab, date, sender in rows:
        last = max(last, rid)
        code, name = bank_of(sender)
        if not code and not any(x and x.lower() in (sender or "").lower() for x in extra):
            continue
        ts = (date or 0) / 1e9 if (date or 0) > 1e12 else (date or 0)
        ts += 978307200   # من 2001
        if ts < since_ts:
            continue
        body = (text or "").strip() or _ab_text(ab)
        if body:
            out.append({"id": "sms-%d" % rid, "src": "sms", "bank": code or "other", "bank_name": name or sender,
                        "sender": sender or "", "at": int(ts), "text": body[:700]})
    return out, last


def spend_mail_fetch(since_sec, extra=()):
    # دومينات البنوك المعروفة + اللي أضفتها أنت (بنوك برا ترسل إيميل، مثل @bank.com)
    doms = [b[3] for b in BANKS if b[3]] + [x.lstrip("@").lower() for x in extra if "." in x or "@" in x]
    rows = mail_fetch_db(since_sec, senders=doms, limit=1500) or []
    out = []
    for e in rows:
        code, name = bank_of(e.get("from", ""))
        try:
            ts = int(datetime.datetime.fromisoformat(e["at"]).timestamp())
        except Exception:
            ts = int(time.time())
        out.append({"id": "mail-%s" % e["id"][:120], "src": "mail", "bank": code or "other", "bank_name": name or e.get("name", ""),
                    "sender": e.get("from", ""), "at": ts, "subject": e.get("subject", ""),
                    "text": ("%s\n%s" % (e.get("subject", ""), e.get("body", "")))[:900]})
    return out


# العملة قبل الرقم أو بعده: «SAR 11» و«11 ريال» و«ريال سعودى 11» (بعض البنوك تكتبها كذا)، أو «مبلغ: … 11»
_CUR = (r"(?:SAR|SR|ر\.?س|ريال(?:\s+سعود[يى])?|USD|EUR|AED|Dhs?|GBP|KWD|BHD|QAR|OMR|EGP|TRY|JPY|"
        r"دولار(?:\s+أمريك[يى])?|يورو|درهم(?:\s+إمارات[يى])?|دينار|جنيه|ليرة|\$|€|£)")
_NUM = r"\d[\d,]*(?:\.\d{1,2})?"
AMOUNT_RE = re.compile(r"%s\s*[:\-]?\s*%s|%s\s*%s|(?:المبلغ|مبلغ|amount)\s*:?\s*[^\d\n]{0,20}%s" % (_CUR, _NUM, _NUM, _CUR, _NUM), re.I)
OTP_RE = re.compile(r"(رمز التحقق|رمز التفعيل|كلمة المرور لمرة|OTP|verification code|one[- ]time|لا تشارك الرمز)", re.I)
BUY_RE = re.compile(r"(شراء|purchase|POS|مدى|mada|apple pay|online|إنترنت|انترنت|نقاط البيع|سحب|withdraw|سداد|فاتورة|bill|"
                    r"payment|خصم|debit|استرداد|refund|reversal|حوالة|transfer|مرفوض|declined|used (?:for|at)|spent|charged|transaction|عملية)", re.I)


def _num(s):
    """«1,234.50» و«45,86» (فاصلة عشرية زي إيصالات PayPal بالأوروبي) و«1.234,50»."""
    t = re.sub(r"[^\d.,]", "", str(s))
    if "," in t and "." in t:
        t = t.replace(".", "").replace(",", ".") if t.rfind(",") > t.rfind(".") else t.replace(",", "")
    elif "," in t:
        t = t.replace(",", ".") if re.fullmatch(r"\d+,\d{1,2}", t) else t.replace(",", "")
    try:
        return float(t or 0)
    except ValueError:
        return 0.0


def spend_paypal_sar(text):
    """إيصال PayPal: «Funding Sources Used … Visa-5423  179,24 SAR» = اللي انخصم فعلاً بالريال (مو سطر سعر التحويل «1 SAR =»)."""
    vals = [_num(m.group(1)) for m in re.finditer(r"(\d[\d.,]*)\s*(?:SAR|ر\.?س)\b(?!\s*=)", text or "", re.I)]
    vals = [v for v in vals if v > 1]
    return max(vals) if vals else 0.0


CAT_HINTS = [
    ("مقاهي", r"starbucks|ستاربكس|dunkin|tims|tim ?horton|half million|barn|كافي|كوفي|cafe|café|coffee|قهو|مقهى|\bcoff\b|"
              r"brew|roast|espresso|latte|elixir|camel step|arabica|% ?arabica|overdose|كرك|karak|mazaj|مزاج|specialty"),
    ("مطاعم وتوصيل", r"jahez|جاهز|hunger|هنقر|mrsool|مرسول|toyou|keeta|كيتا|careem|mcdonald|kfc|albaik|البيك|"
                     r"مطعم|restaurant|pizza|burger|shawarma|شاورما"),
    ("بقالة", r"panda|بنده|danube|الدانوب|tamimi|التميمي|othaim|العثيم|lulu|لولو|carrefour|كارفور|nesto|farm|المزرعة|سوبر ?ماركت|supermarket|ninja|نينجا|nana|نعناع"),
    ("بنزين", r"aldrees|الدريس|sasco|ساسكو|naft|نفط|petromin|بترومين|محطة|fuel|gas station|بنزين"),
    ("اشتراكات", r"netflix|نتفلكس|shahid|شاهد|spotify|apple\.com|icloud|youtube|osn|anghami|أنغامي|starz|chatgpt|openai|anthropic|claude|"
                 r"disney|amazon prime|google one|microsoft|adobe|tod|اشتراك"),
    ("تسوّق", r"amazon|أمازون|noon|نون|namshi|نمشي|shein|شي ان|ikea|ايكيا|extra|اكسترا|jarir|جرير|zara|h&m|centrepoint|سنتربوينت"),
    ("فواتير", r"\bstc\b|mobily|موبايلي|zain|زين|كهرباء|\bsec\b|water|مياه|سداد|فاتورة"),
    ("سفر", r"saudia|السعودية|flynas|ناس|flyadeal|أديل|riyadh ?air|booking\.com|airbnb|marriott|hilton|hotel|فندق|qatar ?airways|emirates"),
    ("صحة", r"pharma|صيدلية|nahdi|النهدي|aldawaa|الدواء|hospital|مستشفى|clinic|عيادة|مختبر|lab"),
    ("ترفيه", r"cinema|سينما|vox|muvi|amc|playstation|steam|xbox|nintendo|webook|ويبوك|تذاكر"),
]


def cat_hint(merchant, text=""):
    for cat, pat in CAT_HINTS:
        if re.search(pat, merchant or "", re.I):
            return cat
    if not merchant:   # بدون اسم متجر: ندوّر في نص الرسالة كلها
        for cat, pat in CAT_HINTS:
            if re.search(pat, text or "", re.I):
                return cat
    return "ثاني"


_FXCODES = r"USD|EUR|GBP|AED|KWD|BHD|QAR|OMR|EGP|JOD|TRY|INR|CNY|JPY"
_FXPAIR = re.compile(r"\b(" + _FXCODES + r")\s*([\d,]+(?:\.\d+)?)\s*\(\s*(?:SAR|ر\.?س|ريال)\s*([\d,]+(?:\.\d+)?)\s*\)"
                     r"|([\d,]+(?:\.\d+)?)\s*(" + _FXCODES + r")\s*\(\s*([\d,]+(?:\.\d+)?)\s*(?:SAR|ر\.?س|ريال)\s*\)", re.I)


def spend_fx_pair(text):
    """«مبلغ: USD 23.00 (SAR 86.30)»: العملة الأصلية والمبلغ بالريال من نفس الرسالة (أدق من أي تحويل)."""
    m = _FXPAIR.search(text or "")
    if not m:
        return None
    if m.group(1):
        cur, amt, sar = m.group(1), m.group(2), m.group(3)
    else:
        amt, cur, sar = m.group(4), m.group(5), m.group(6)
    amt, sar = _num(amt), _num(sar)
    return (cur.upper(), amt, sar) if amt > 0 and sar > 0 else None


def spend_guess(m):
    """لو ما فيه موديل: نطلّع المبلغ والمتجر بالتقريب."""
    t = m["text"]
    pp_buy = r"receipt for your payment|payment to|you paid|automatic payment|you authori[sz]ed|pre-?approved payment|your order"
    typ = ("declined" if re.search(r"مرفوض|declined", t, re.I) else
           "refund" if re.search(r"استرداد|refund|reversal|مسترد", t, re.I) else
           # PayPal: «وصلك فلوس» دخل، و«دفعت لمتجر» شراء، و«أرسلت لشخص» تحويل
           "transfer_in" if re.search(r"you(?:'ve| have) got money|you(?:'ve| have) received|sent you|received a payment", t, re.I) else
           "purchase" if re.search(pp_buy, t, re.I) else
           "transfer_out" if re.search(r"you sent", t, re.I) else
           "transfer_in" if re.search(r"حوالة واردة|incoming transfer|إيداع|deposit|credited", t, re.I) else
           "transfer_out" if re.search(r"حوالة|transfer", t, re.I) else
           "withdrawal" if re.search(r"سحب|withdraw|ATM|صراف", t, re.I) else
           "bill" if re.search(r"سداد|فاتورة|bill", t, re.I) else
           "purchase" if re.search(r"شراء|purchase|POS|مدى|mada|apple pay|used (?:for|at)|spent|charged|"
                                   r"(?:تم )?استخدام بطاقت|استخدمت بطاقت|your card (?:was|has been) used|عملية (?:على|ب)بطاقت", t, re.I) else "other")
    a = AMOUNT_RE.search(t)
    n = re.search(r"\d[\d,]*(?:\.\d{1,2})?", a.group(0)) if a else None
    amt = _num(n.group(0)) if n else 0
    cur = "SAR"
    if a:
        w = t[a.start():a.end() + 25]   # «مبلغ: 45 دولار»: العملة بعد الرقم
        for c in FX:
            if c in w.upper():
                cur = c
        if "$" in w or "دولار" in w:
            cur = "USD"
        elif "يورو" in w or "€" in w:
            cur = "EUR"
        elif "درهم" in w or re.search(r"\bDhs?\b", w):
            cur = "AED"
        elif "£" in w or "جنيه إسترليني" in w:
            cur = "GBP"
        elif re.search(r"SAR|ريال|ر\.?س", w, re.I):
            cur = "SAR"
    mer = (re.search(r"(?:payment to|you paid(?: \S+){0,2} to|sent (?:a payment of )?\S+(?: \w{3})? to)\s+([^\n:*]{2,40})", t, re.I) or
           re.search(r"(?:لدى|من|في|\bat|merchant|\bIn)\s*:?\s+([^\n:*]{2,40})", t, re.I))
    merchant = ""
    if mer:
        merchant = re.split(r"\s+(?:was|on|card|using|with|for|بطاقة|بتاريخ|في|عبر)\b|\s+\d|[،,.]", mer.group(1).strip(), maxsplit=1, flags=re.I)[0]
        merchant = " ".join(merchant.split()[:3])
    card = re.search(r"(?:ending(?: in)?|تنتهي ب|المنتهية ب(?:الرقم)?|منتهية ب(?:الرقم)?|\*|x{2,}|•+|بطاقة[^\d\n]{0,12})\s*(\d{4})\b", t, re.I)
    return {"type": typ, "amount": amt, "currency": cur, "merchant": merchant[:40],
            "card": card.group(1) if card else "", "category": cat_hint(merchant, t)}


SPEND_PROMPT = """Extract bank card transactions from these Saudi bank SMS/emails (Arabic or English).
For EACH message return one object: {"i": index, "type": one of ["purchase","refund","withdrawal","bill","transfer_out","transfer_in","card_payment","declined","otp","other"],
"amount": number (the transaction amount), "currency": "SAR"|"USD"|..., "amount_sar": number or null (if the message also shows the SAR amount),
"merchant": short clean merchant name (e.g. "جاهز", "Netflix", "Panda") or "", "card": last 4 digits or "",
"category": one of %s}
Rules: credit card bill payment = card_payment. Salary/incoming = transfer_in. A declined or failed operation = declined.
PayPal: a receipt/payment to a merchant or subscription = purchase; money sent to a person = transfer_out; money received = transfer_in.
Return JSON: {"items": [ ... ]} with exactly one item per message.

Messages:
%s"""


# رسايل العروض والدعايات («استرداد نقدي عند إنفاق 10,000 ريال…»): فيها مبالغ بس ما هي عمليات
PROMO_RE = re.compile(r"(عرض|عروض|العرض|استرداد نقدي|الاسترداد النقدي|كاش ?باك|cash ?back|نقاط(?! ?البيع)|نقطة|Membership Rewards|rewards|"
                      r"مكافآت|احصل على|اكسب|سجّ?ل الآن|استمتع|خلال الفترة|ساري حتى|الشروط والأحكام|T&C|\boffer\b|\bearn\b|promo|"
                      r"خصم \d+ ?[%٪]|discount|لا تفوّ?ت|عزيزي عضو البطاقة)", re.I)
TXN_RE = re.compile(r"(تم (?:استخدام|خصم|الشراء|شراء|سحب|سداد)|عملية (?:شراء|سحب)|بطاقتك المنتهية|المنتهية بالرقم|"
                    r"نقاط البيع|\bPOS\b|[*•x]+\d{4}\b|بطاقة[^\d\n]{0,25}\d{4}|card[^\d\n]{0,15}\d{4}|شراء (?:عبر|انترنت|إنترنت|محلي|دولي)|ending (?:in )?\d{4}|approved|declined|مرفوضة|تمت عملية|was used|has been used|purchase (?:of|at)|مبلغ العملية)", re.I)


# شحن المحفظة (من بطاقتك لمحفظة STC Bank / urpay / برق…): فلوسك تنتقل، مو مصروف.
# المصروف الحقيقي ينحسب لما تصرف من المحفظة نفسها (رسالتها لحالها).
WALLET_RE = re.compile(r"stc ?bank|stc ?pay|stcpay|اس تي سي|urpay|يو ?ار ?باي|يوآر ?باي|\bbarq\b|برق|mobily ?pay|موبايلي ?باي|"
                       r"tweeq|تويق|hala ?(?:wallet|pay)|friendi ?pay|alinma ?pay|انماء ?باي|wallet|محفظ", re.I)
TOPUP_RE = re.compile(r"(?:شحن|تعبئة|إضافة|اضافة)\s+(?:ال)?(?:رصيد|محفظ|حساب|أموال|اموال|مبلغ)|top.?up|add(?:ed)? (?:money|funds)|"
                      r"إيداع في (?:ال)?محفظ|تم إيداع|تم ايداع", re.I)
# اشتراكات معروفة: غيرها لازم يتكرر بمبلغ قريب أكثر من مرة عشان يصير «اشتراك»
KNOWN_SUBS = re.compile(r"netflix|نتفلكس|youtube|يوتيوب|google ?(?:one|play|storage)|spotify|سبوتيفاي|anghami|أنغامي|apple\.com|apple ?(?:music|tv|one)|"
                        r"itunes|icloud|shahid|شاهد|\bosn\b|starz|disney|prime ?video|amazon ?prime|microsoft|office ?365|xbox|playstation|\bpsn\b|"
                        r"nintendo|chatgpt|openai|anthropic|claude|adobe|canva|notion|dropbox|github|zoom|linkedin|duolingo|plus\b|بلس|"
                        r"stc ?tv|jawwy|\btod\b|bein|telfaz|deezer|audible|kindle|patreon|medium|gym|fitness|نادي|اشتراك|subscription", re.I)
SUB_NOT = ("بنزين", "بقالة", "مطاعم وتوصيل", "مقاهي")

# موقع كل خدمة معروفة: البوابة تجيب الشعار من موقعها نفسه (ما نستخدم خدمة شعارات ثانية)
SUB_DOMAINS = [
    (r"netflix|نتفلكس", "netflix.com"), (r"youtube|يوتيوب", "youtube.com"), (r"google ?(?:one|storage)", "one.google.com"),
    (r"google ?play", "play.google.com"), (r"spotify|سبوتيفاي", "spotify.com"), (r"anghami|أنغامي", "anghami.com"),
    (r"icloud", "icloud.com"), (r"apple ?music", "music.apple.com"), (r"apple ?tv", "tv.apple.com"), (r"apple|itunes", "apple.com"),
    (r"shahid|شاهد", "shahid.mbc.net"), (r"\bosn\b", "osnplus.com"), (r"starz", "starzplay.com"), (r"disney", "disneyplus.com"),
    (r"prime ?video|amazon ?prime", "primevideo.com"), (r"office ?365|microsoft", "microsoft.com"), (r"xbox", "xbox.com"),
    (r"playstation|\bpsn\b", "playstation.com"), (r"nintendo", "nintendo.com"), (r"chatgpt|openai", "openai.com"),
    (r"anthropic|claude", "claude.ai"), (r"adobe", "adobe.com"), (r"canva", "canva.com"), (r"notion", "notion.so"),
    (r"dropbox", "dropbox.com"), (r"github", "github.com"), (r"zoom", "zoom.us"), (r"linkedin", "linkedin.com"),
    (r"duolingo", "duolingo.com"), (r"stc ?tv|jawwy", "stctv.com"), (r"\btod\b|bein", "tod.tv"), (r"telfaz", "telfaz11.com"),
    (r"deezer", "deezer.com"), (r"audible", "audible.com"), (r"kindle", "amazon.com"), (r"patreon", "patreon.com"),
    (r"medium", "medium.com"), (r"figma", "figma.com"), (r"1password", "1password.com"), (r"bitwarden", "bitwarden.com"),
    (r"tailscale", "tailscale.com"), (r"cloudflare", "cloudflare.com"), (r"digitalocean", "digitalocean.com"),
    (r"x ?premium|twitter", "x.com"), (r"snapchat", "snapchat.com"), (r"telegram", "telegram.org"),
]
_SUB_DOMAINS = [(re.compile(a, re.I), b) for a, b in SUB_DOMAINS]
LOGO_DIR = os.path.join(HOME, "logos")
_DOMAIN_RE = re.compile(r"^(?=.{4,80}$)([a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?\.)+[a-z]{2,24}$")


# ── الودجتات: بيانات الودجتات الجاهزة، والودجتات اللي تسويها من المحادثة ──
WIDGET_BLOCKS = {
    "spend_today": "صرفت اليوم", "spend_month": "مصروف الشهر", "budget": "الميزانية", "ships": "الشحنات",
    "next_ship": "آخر شحنة", "subs_left": "الاشتراكات", "next_sub": "التجديد الجاي", "booking": "حجزك الجاي",
}
WIDGET_CUES = [
    ("spend_today", r"(?:صرف|مصروف|صرفت).{0,8}(?:اليوم|يومي)|today'?s? spend"),
    ("spend_month", r"(?:مصروف|صرف).{0,6}(?:الشهر|شهري)|month"),
    ("budget", r"ميزاني|budget"),
    ("ships", r"شحن|طلبات|توصيل|ship|deliver"),
    ("subs_left", r"اشتراك|تجديد|subscri"),
    ("booking", r"حجز|رحل|طيار|سفر|flight|trip|booking"),
]


def widgets_file(uid):
    return _mem_file(uid, "widgets")


def widget_suggest(text):
    t = (text or "").lower()
    keys = [k for k, rx in WIDGET_CUES if re.search(rx, t, re.I)]
    if "spend_today" in keys and "spend_month" in keys and not re.search(r"الشهر", t):
        keys.remove("spend_month")
    if not keys and re.search(r"صرف|مصروف|spend", t):
        keys = ["spend_month"]
    if "ships" in keys and len(keys) <= 2:
        keys.append("next_ship")
    if "subs_left" in keys and len(keys) <= 3:
        keys.append("next_sub")
    keys = list(dict.fromkeys(keys))[:4] or ["spend_today", "ships", "next_ship"]
    m = re.search(r"(?:سمّ?ه|سميه|اسمه|بعنوان|name it)\s+[«\"']?([^\"»'\n،,.]{2,20})", text or "", re.I)
    name = (m.group(1).strip() if m else "") or ("يومي" if "spend_today" in keys else WIDGET_BLOCKS[keys[0]])
    return {"name": name[:20], "keys": keys}


def subs_month(subs):
    """أيام الشهر الحالي اللي فيها تجديد (اللي انخصم واللي جاي)، لودجت تقويم الاشتراكات."""
    today = datetime.date.today()
    m0 = today.replace(day=1)
    m1 = (m0 + datetime.timedelta(days=32)).replace(day=1)
    t0, t1 = time.mktime(m0.timetuple()), time.mktime(m1.timetuple())
    out = []
    for x in subs:
        for h in x.get("history", []):
            if t0 <= h["at"] < t1:
                out.append({"day": datetime.date.fromtimestamp(h["at"]).day, "name": x["name"], "amount": h["sar"],
                            "domain": x.get("domain", ""), "paid": True})
        nxt = datetime.date.fromtimestamp(x["next"])
        for _ in range(3):
            if nxt >= m1:
                break
            if nxt >= m0 and not any(o["name"] == x["name"] and o["day"] == nxt.day for o in out):
                out.append({"day": nxt.day, "name": x["name"], "amount": x["amount"], "domain": x.get("domain", ""), "paid": False})
            if x.get("period") == "year":
                break
            nxt = (nxt.replace(day=1) + datetime.timedelta(days=32)).replace(day=min(nxt.day, 28))
    return sorted(out, key=lambda o: o["day"])


def widgets_data(u, draft=None):
    """كل اللي تحتاجه الودجتات في طلب واحد (المالك بس)."""
    uid = u["id"]
    now = time.time()
    d = spend_load(uid)
    sm = spend_summary(d)
    today0 = time.mktime(datetime.date.today().timetuple())
    today = sum(t["sar"] * (-1 if t["type"] == "refund" else 1) for t in d["tx"].values() if spend_counted(d, t) and t["at"] >= today0)
    month_end = time.mktime((datetime.date.today().replace(day=1) + datetime.timedelta(days=32)).replace(day=1).timetuple())
    subs = spend_subs(d)
    left = [x for x in subs if x["next"] < month_end]
    lst = auto_listing(u)
    books = [b for b in lst.get("bookings", []) if not b.get("cancelled") and (b.get("start_ts") or 0) > now - 3600]
    b = books[0] if books else None
    ships = lst.get("shipments", [])[:4]
    out = {
        "at": int(now),
        "spend": {"enabled": bool(d["settings"].get("enabled")), "total": round(sm["total"], 2), "budget": sm.get("budget") or 0,
                  "days_left": sm.get("days_left", 0), "month": sm.get("month", ""), "today": round(today, 2),
                  "cats": sm.get("cats", [])[:3]},
        "subs": {"left": round(sum(x["amount"] for x in left), 2), "count": len(left),
                 "items": [{"name": x["name"], "amount": x["amount"], "next": x["next"], "domain": x.get("domain", "")} for x in subs[:3]],
                 "month": subs_month(subs)},
        "ships": [{"vendor": x.get("vendor") or x.get("carrier") or "شحنة", "status": x.get("status", ""), "eta": x.get("eta", "")} for x in ships],
        "booking": ({"title": b.get("title", ""), "type": b.get("type", ""), "start": int(b.get("start_ts") or 0),
                     "leave": int(b.get("leave_at") or 0)} if b else None),
    }

    def block(k):
        if k == "spend_today":
            return {"key": k, "label": "صرفت اليوم", "value": _money(today), "sub": "ريال"}
        if k == "spend_month":
            return {"key": k, "label": "مصروف الشهر", "value": _money(sm["total"]), "sub": "باقي %d يوم" % sm.get("days_left", 0)}
        if k == "budget":
            bud = sm.get("budget") or 0
            return {"key": k, "label": "الميزانية", "value": ("%d٪" % round(sm["total"] / bud * 100)) if bud else "—",
                    "sub": ("من %s" % _money(bud)) if bud else "ما حطيت ميزانية", "progress": min(1, sm["total"] / bud) if bud else 0}
        if k == "ships":
            return {"key": k, "label": "الشحنات", "value": str(len(lst.get("shipments", []))), "sub": "ماشية"}
        if k == "next_ship":
            x = ships[0] if ships else None
            return {"key": k, "label": "آخر شحنة", "value": (x.get("vendor") or "شحنة") if x else "ما فيه", "sub": x.get("status", "") if x else "",
                    "tone": "warn" if x and "للتوصيل" in (x.get("status") or "") else ""}
        if k == "subs_left":
            return {"key": k, "label": "الاشتراكات", "value": _money(out["subs"]["left"]), "sub": "باقي هالشهر"}
        if k == "next_sub":
            x = subs[0] if subs else None
            return {"key": k, "label": "التجديد الجاي", "value": x["name"][:18] if x else "ما فيه",
                    "sub": (time.strftime("%d/%m", time.localtime(x["next"])) + " · " + _money(x["amount"])) if x else ""}
        if k == "booking":
            return {"key": k, "label": "حجزك الجاي", "value": (b.get("title") or "")[:22] if b else "ما فيه",
                    "sub": time.strftime("%d/%m %H:%M", time.localtime(b["start_ts"])) if b and b.get("start_ts") else ""}
        return None

    out["custom"] = [{"id": w["id"], "name": w["name"], "keys": w["keys"], "blocks": [x for x in map(block, w["keys"]) if x]}
                     for w in load(widgets_file(uid), [])]
    if draft:
        # معاينة قبل الحفظ (ما تنحفظ)
        keys = [k for k in draft.get("keys", []) if k in WIDGET_BLOCKS][:4]
        out["draft"] = {"id": str(draft.get("id") or ""), "name": draft.get("name", "")[:20], "keys": keys,
                        "blocks": [x for x in map(block, keys) if x]}
    out["catalog"] = [{"key": k, "label": v} for k, v in WIDGET_BLOCKS.items()]
    return out


def sub_domain(d, key, name):
    """الموقع: اللي حطيته بنفسك، أو من قائمة الخدمات المعروفة."""
    own = d.get("sub_domain", {}).get(key)
    if own:
        return own
    return next((dom for rx, dom in _SUB_DOMAINS if rx.search(name or "")), "")


def logo_allowed(dom, uid):
    if not _DOMAIN_RE.match(dom or ""):
        return False
    if any(dom == b for _, b in SUB_DOMAINS):
        return True
    return dom in spend_load(uid).get("sub_domain", {}).values()


def logo_fetch(dom):
    """شعار الموقع: apple-touch-icon أو أيقونة الصفحة. ينحفظ في logos/ ويتحمّل مرة وحدة (والفاشل نعيده بعد أسبوع)."""
    os.makedirs(LOGO_DIR, exist_ok=True)
    fp = os.path.join(LOGO_DIR, dom + ".img")
    miss = os.path.join(LOGO_DIR, dom + ".miss")
    if os.path.exists(fp):
        with open(fp, "rb") as f:
            return f.read()
    if os.path.exists(miss) and time.time() - os.path.getmtime(miss) < 7 * 86400:
        return None
    ua = {"User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 14_0) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.0 Safari/605.1.15"}

    def get(url, limit):
        if not public_url_ok(url):
            return None, ""
        try:
            with _PUBLIC_OPENER.open(urllib.request.Request(url, headers=ua), timeout=8) as r:
                return r.read(limit + 1), r.headers.get("Content-Type", "")
        except Exception:
            return None, ""

    base = "https://" + dom
    cands = [base + "/apple-touch-icon.png"]
    html, _ = get(base + "/", 600_000)
    if html:
        page = html.decode("utf-8", "replace")
        links = re.findall(r"(?is)<link\b[^>]*>", page)
        def score(tag):
            rel = (re.search(r'rel=["\']([^"\']+)', tag, re.I) or [None, ""])[1].lower()
            size = max([int(x) for x in re.findall(r"(\d{2,3})x\d{2,3}", tag)] or [0])
            return (2 if "apple-touch-icon" in rel else 1 if "icon" in rel.split() else 0), size
        for tag in sorted(links, key=score, reverse=True):
            if score(tag)[0] == 0:
                break
            href = (re.search(r'href=["\']([^"\']+)', tag, re.I) or [None, ""])[1]
            if href and not href.startswith("data:") and not href.lower().endswith(".svg"):
                cands.insert(0 if score(tag)[0] == 2 else len(cands), urllib.parse.urljoin(base + "/", htmllib.unescape(href)))
    cands.append(base + "/favicon.ico")
    for u in cands[:6]:
        data, ctype = get(u, 400_000)
        if data and 200 < len(data) <= 400_000 and (ctype.startswith("image/") or data[:4] in (b"\x89PNG", b"\x00\x00\x01\x00") or data[:3] == b"\xff\xd8\xff"):
            with open(fp, "wb") as f:
                f.write(data)
            return data
    open(miss, "w").close()
    return None


def spend_is_topup(t):
    """شحن محفظة من بطاقة/بنك ثاني (مو صرف من داخل المحفظة)."""
    text, merchant, bank = t.get("text", ""), t.get("merchant", ""), t.get("bank_name", "")
    if TOPUP_RE.search(text):
        return True
    if not merchant or not WALLET_RE.search(merchant):
        return False
    # المحفظة اسمها هو «المتجر»: إما رسالة بنكك إنك دفعت للمحفظة، أو رسالة المحفظة إن رصيدك انشحن
    return not WALLET_RE.search(bank) or _sub_key(merchant) == _sub_key(bank)


def spend_is_promo(text):
    return bool(PROMO_RE.search(text or "")) and not TXN_RE.search(text or "")


def spend_parse(msgs, model):
    out = {}
    cands = []
    for m in msgs:
        if OTP_RE.search(m["text"]) and not re.search(r"شراء|purchase", m["text"], re.I):
            continue
        if not AMOUNT_RE.search(m["text"]) or not BUY_RE.search(m["text"]):
            continue
        if spend_is_promo(m["text"]):
            continue   # عرض أو دعاية، مو عملية
        cands.append(m)
    for k in range(0, len(cands), 12):
        batch = cands[k:k + 12]
        items = {}
        if model:
            try:
                r = ask_json(model, SPEND_PROMPT % (json.dumps(SPEND_CATS, ensure_ascii=False),
                                                    "\n\n".join("[%d] (%s) %s" % (i, m["bank_name"], m["text"][:450]) for i, m in enumerate(batch))),
                             timeout=240, num_ctx=4096)
                items = {int(x.get("i", -1)): x for x in (r.get("items") or []) if isinstance(x, dict)}
            except Exception as e:
                sys.stderr.write("spend parse: %s\n" % e)
        for i, m in enumerate(batch):
            x = items.get(i) or spend_guess(m)
            if str(x.get("type", "other")) in ("other", "otp"):
                g = spend_guess(m)   # الموديل ما عرفها، والتقريب يشوفها عملية («تم استخدام بطاقتك…»)
                if g["type"] not in ("other", "declined", "transfer_in") and g["amount"] > 0:
                    x = {**g, "merchant": x.get("merchant") or g["merchant"], "card": x.get("card") or g["card"]}
            typ = str(x.get("type", "other"))
            amt = _num(x.get("amount"))
            if typ in ("otp", "other", "declined", "transfer_in", "card_payment") or amt <= 0:
                continue
            cur = str(x.get("currency") or "SAR").upper()[:3]
            sar = _num(x.get("amount_sar")) if x.get("amount_sar") not in (None, "") else 0
            approx = False
            fx = spend_fx_pair(m["text"])
            if fx:
                cur, amt, sar = fx   # الرسالة فيها المبلغين: نصدّقها مو الموديل
            if m.get("bank") == "paypal" and cur != "SAR":
                mt = re.search(r"\bTotal\s*:?\s*\$?\s*(\d[\d.,]*)", m["text"], re.I)
                if mt and _num(mt.group(1)):
                    amt = _num(mt.group(1))   # الإجمالي مع الضريبة، مو أول رقم (Subtotal)
                if spend_paypal_sar(m["text"]):
                    sar = spend_paypal_sar(m["text"])
            if cur != "SAR" and not sar:
                sar, approx = round(amt * FX.get(cur, 1.0), 2), True
            cat = x.get("category") if x.get("category") in SPEND_CATS else "ثاني"
            if cat == "اشتراكات" and not KNOWN_SUBS.search(str(x.get("merchant") or "") + " " + m["text"][:200]):
                cat = "ثاني"   # الموديل يحط «اشتراكات» على أي شي: نتأكد إنه اشتراك معروف
            if cat == "ثاني":
                cat = cat_hint(str(x.get("merchant") or ""), m["text"])
            if typ in SPEND_COUNTED and spend_is_topup({"text": m["text"], "merchant": str(x.get("merchant") or ""),
                                                        "bank_name": m["bank_name"]}):
                typ = "topup"   # شحن محفظة: ما ينحسب مصروف
            out[m["id"]] = {"id": m["id"], "at": m["at"], "type": typ, "amount": round(amt, 2), "currency": cur,
                            "sar": round(sar if cur != "SAR" else amt, 2), "approx": approx,
                            "merchant": _norm(str(x.get("merchant") or ""))[:40], "card": re.sub(r"\D", "", str(x.get("card") or ""))[-4:],
                            "category": cat, "bank": m["bank"], "bank_name": m["bank_name"], "src": m["src"],
                            "subject": m.get("subject", "")[:120], "text": m["text"][:300]}
    return out


SMS_SRC = {"sms", "iphone", "android", "paste"}
SPEND_PARSER_V = 2   # زِده لما يتحسن قارئ الرسايل


def _fp(t):
    return re.sub(r"\s+", "", t.get("text") or "")[:200]


def _dupe(tx, all_tx):
    """نفس العملية جت من أكثر من مكان: الرسالة من الماك ومن الجوال، أو الرسالة وإيميل البنك أو فاتورة المتجر.
    عمليتين حقيقيتين بنفس المبلغ (قهوتين ورا بعض) ما ندمجها: كل رسالة لها نص مختلف."""
    fam = lambda x: "sms" if x["src"] in SMS_SRC else "ap" if x["src"] == "applepay" else "mail"
    fam, fp = fam(tx), _fp(tx)
    for y in all_tx.values():
        if y["id"] == tx["id"] or y.get("type") != tx.get("type"):
            continue
        card_ok = not tx["card"] or not y["card"] or y["card"] == tx["card"]
        same_cur = tx.get("currency") == y.get("currency")
        if same_cur:
            amt_ok = abs(y["amount"] - tx["amount"]) < 0.01
        else:   # عملة ثانية: الإيميل يكتبها بالدولار والرسالة بالريال، والصرف بالتقريب
            amt_ok = abs(y["sar"] - tx["sar"]) <= max(0.5, 0.04 * tx["sar"])
        dt = abs(y["at"] - tx["at"])
        yfam = "sms" if y["src"] in SMS_SRC else "ap" if y["src"] == "applepay" else "mail"
        if fam == yfam == "sms":
            if fp and fp == _fp(y):
                return True       # نفس الرسالة: من الماك ومن الجوال
            if y["src"] != tx["src"] and amt_ok and card_ok and dt < 300:
                return True       # نفس الرسالة بس النص اختلف شوي (مسافات أو سطر)
            continue
        if not (amt_ok and card_ok):
            continue
        m1, m2 = _norm(tx.get("merchant") or "").lower()[:5], _norm(y.get("merchant") or "").lower()[:5]
        if fam == yfam == "ap":
            continue          # عمليتين Apple Pay بنفس المبلغ: حقيقيتين (المكرر نفسه ينمسك بالرقم)
        if fam == yfam == "mail":
            if dt < 900:
                return True
        elif dt < 6 * 3600 or (m1 and m1 == m2 and dt < 48 * 3600):
            return True           # رسالة البنك + إيميله (الإيميل أحياناً يتأخر)
    return False


BANK_TEXT = [(b[0], b[1], p) for b in BANKS for p in [{
    "amex": r"american express|amex", "alinma": r"الإنماء|الانماء|alinma", "rajhi": r"الراجحي|rajhi",
    "bilad": r"البلاد|bilad", "saib": r"الاستثمار|saib", "sab": r"\bsabb?\b", "snb": r"الأهلي|الاهلي|snb|alahli",
    "bsf": r"الفرنسي|fransi|bsf", "alinmapay": r"alinma ?pay|الإنماء باي|انماء باي", "stcbank": r"stc ?bank|stc ?pay|إس تي سي بنك",
    "barq": r"\bbarq\b|برق", "d360": r"d360|d 360", "paypal": r"paypal"}[b[0]]]]


def spend_phone_msgs(raw, src, extra, keep_all=False):
    """رسايل جاية من الجوال: نعرف البنك من المرسل، وإذا ما فيه مرسل (اختصار الآيفون) من نص الرسالة."""
    out = []
    now = int(time.time())
    for r in raw:
        if not isinstance(r, dict):
            continue
        text = str(r.get("text") or "").strip()[:1500]
        if len(text) < 8:
            continue
        sender = re.sub(r"[^\w .@+-]", "", str(r.get("sender") or ""))[:40]
        code, name = bank_of(sender) if sender else (None, None)
        if not code:
            for c, n, pat in BANK_TEXT:
                if re.search(pat, text[:300], re.I):
                    code, name = c, n
                    break
        if not code and not keep_all and src == "android" and not any(x and x.lower() in sender.lower() for x in extra):
            continue   # الأندرويد يرسل من مرسلين يشبهون البنوك، ونتأكد هنا
        try:
            at = int(float(r.get("at") or now))
        except (TypeError, ValueError):
            at = now
        if at > 1e12:
            at //= 1000
        at = min(max(at, now - 400 * 86400), now + 300)
        key = hashlib.sha1(("%s|%s" % (re.sub(r"\s+", " ", text), at // 86400 if src == "paste" else "")).encode()).hexdigest()[:16]
        out.append({"id": "%s-%s" % ({"iphone": "ip", "android": "an", "paste": "ps"}[src], r.get("id") and
                                     re.sub(r"\W", "", str(r["id"]))[:20] or key),
                    "src": src, "bank": code or "other", "bank_name": name or sender or "رسالة بنك",
                    "sender": sender, "at": at, "text": text[:700]})
    return out


_AR_DIG = str.maketrans("٠١٢٣٤٥٦٧٨٩٫٬", "0123456789.,")
_CARD_CUR = {"kast": "USD", "ether": "USD", "plasma": "USD", "redot": "USD"}


def spend_applepay_tx(req):
    """عملية Apple Pay من الاختصارات. المبلغ يجي نص حسب لغة الجوال: «$12.50» أو «12.50 US$» أو «١١٫٠٠ ر.س»."""
    raw = str(req.get("amount_text") or "").translate(_AR_DIG).strip()[:40]
    n = re.search(r"\d[\d,]*(?:\.\d{1,2})?", raw)
    if not n:
        return None
    amt = _num(n.group(0))
    if amt <= 0:
        return None
    card = _norm(str(req.get("card_name") or ""))[:30] or "Apple Pay"
    merchant = _norm(str(req.get("merchant") or ""))[:40]
    up = raw.upper()
    cur = next((c for c in FX if c in up), None)
    if not cur:
        cur = ("USD" if "$" in raw else "EUR" if "€" in raw else "GBP" if "£" in raw else
               "SAR" if re.search(r"ر\.?س|ريال|SR", raw) else
               next((v for k, v in _CARD_CUR.items() if k in card.lower()), "SAR"))
    now = int(time.time())
    slug = re.sub(r"[^a-z0-9]+", "", card.lower())[:16] or "applepay"
    key = hashlib.sha1(("%s|%s|%s|%s" % (amt, cur, merchant, card)).encode()).hexdigest()[:12]
    tid = "ap-%s-%d" % (key, now // 120)   # نفس العملية لو الاختصار انعاد خلال دقيقتين
    sar = round(amt * FX.get(cur, 1.0), 2)
    return {"id": tid, "src": "applepay", "type": "purchase", "amount": amt, "currency": cur, "sar": sar,
            "approx": cur != "SAR", "merchant": merchant, "card": "", "category": cat_hint(merchant, merchant),
            "bank": "ap-" + slug, "bank_name": card, "at": now, "text": "Apple Pay · %s · %s %s" % (merchant, raw, card)}


_INGEST = threading.Lock()


def spend_ingest(uid, msgs, src, parsed=None):
    """يقرأ رسايل الجوال ويضيف العمليات، ويرسل إشعار لكل عملية جديدة."""
    if not msgs:
        return
    with _INGEST:   # رسالتين ورا بعض: وحدة وحدة عشان التكرار
        d = spend_load(uid)
        st = d["settings"]
        if not st["enabled"]:
            return
        if d.get("parser_v", 0) < SPEND_PARSER_V:
            # القارئ تحسّن: الرسايل اللي ما فهمناها قبل نقرأها من جديد لو انرسلت مرة ثانية
            d["seen_phone"], d["parser_v"] = [], SPEND_PARSER_V
        msgs = [m for m in msgs if m["id"] not in d["tx"] and m["id"] not in d.get("seen_phone", [])]
        if not msgs:
            return
        if parsed is None:
            model = pick_local_model("")
            msgs.sort(key=lambda m: m["at"], reverse=True)
            # رسالة أو رسالتين: الموديل (أدق). دفعة قديمة كبيرة (الأندرويد أول مرة): بالتقريب
            parsed = spend_parse(msgs[:12], model) if len(msgs) <= 12 else spend_parse(msgs, "")
        d["seen_phone"] = (d.get("seen_phone", []) + [m["id"] for m in msgs])[-5000:]
        now = time.time()
        if src != "paste":
            ph = d["status"].setdefault(src, {"ok": True})
            ph.update({"ok": True, "at": int(now), "found": ph.get("found", 0) + len(msgs)})
            banks = set(ph.get("banks") or [])
            banks.update(m["bank_name"] for m in msgs if m["bank"] != "other")
            ph["banks"] = sorted(banks)[:12]
        added = []
        for k, tx in sorted(parsed.items(), key=lambda kv: kv[1]["at"]):
            if k in d["tx"] or _dupe(tx, d["tx"]):
                continue
            d["tx"][k] = tx
            added.append(tx)
            if tx["card"]:
                d["cards"].setdefault("%s-%s" % (tx["bank"], tx["card"]),
                                      {"bank": tx["bank"], "bank_name": tx["bank_name"], "card": tx["card"], "include": True, "src": src})
        if src != "paste":
            for tx in added:
                _spend_tx_push(uid, d, tx, time.time())
        _spend_merge_save(uid, d)


def _spend_tx_push(uid, d, tx, now):
    """إشعار العملية الجديدة، من أي طريق وصلت أول (الجوال أو رسايل الماك أو الإيميل)، ومرة وحدة بس."""
    st = d["settings"]
    key = "tx-" + tx["id"]
    spend_paypal_twins(d)
    if tx.get("sar_from_bank"):
        d["sent"][key] = int(now)   # نفس عملية البنك اللي جاك إشعارها
        return
    if key in d["sent"] or not spend_counted(d, tx) or now - tx["at"] > 6 * 3600:
        return   # القديمة (أول مرة) بدون إشعارات
    d["sent"][key] = int(now)
    big = st["big"] and tx["sar"] >= st["big"]
    if st.get("each", True) or big:
        s = spend_summary(d)
        left = (" · باقي من حد الشهر %s ريال" % _money(max(st["budget"] - s["total"], 0))) if st["budget"] else ""
        amt = ("{:,.2f}" if tx["sar"] != int(tx["sar"]) else "{:,.0f}").format(tx["sar"])
        send_push(uid, ("عملية بـ %s ريال" if big else "%s ريال") % amt,
                  "%s · %s%s%s" % (tx["merchant"] or tx["bank_name"], tx["category"],
                                   (" · %s %s" % (_money(tx["amount"]), tx["currency"])) if tx["currency"] != "SAR" else "", left),
                  {"open": "spend"})
    try:
        spend_alerts_tx(uid, d, tx, now)
    except Exception as e:
        sys.stderr.write("spend alerts: %s\n" % e)
    if st["subs"] and tx["category"] == "اشتراكات" and tx["merchant"]:
        old = [y for y in d["tx"].values() if y["id"] != tx["id"] and y["merchant"] == tx["merchant"]
               and tx["at"] - 70 * 86400 < y["at"] < tx["at"]]
        if not old:
            send_push(uid, "اشتراك جديد", "%s بـ %s ريال كل شهر" % (tx["merchant"], _money(tx["sar"])), {"open": "spend"})
        elif tx["sar"] > max(y["sar"] for y in old) + 0.5:
            send_push(uid, "اشتراك زاد سعره", "%s صار %s ريال" % (tx["merchant"], _money(tx["sar"])), {"open": "spend"})


def spend_tick(uid, force=False):
    """يقرأ الجديد ويحدّث spend.json، ويرسل التنبيهات."""
    if not _SPEND_LOCK.acquire(blocking=False):
        return
    try:
        _spend_tick(uid, force)
    finally:
        _SPEND_LOCK.release()


def _spend_tick(uid, force):
    u = find_user_by_id(uid)
    if not u or u.get("role") != "owner":
        return
    d = spend_load(uid)
    st = d["settings"]
    if not st["enabled"]:
        return
    now = time.time()
    first = not d["tx"] and not d["sms_row"] and not d["mail_at"]
    # أول مرة: من بداية الشهر اللي فات (عشان المقارنة)
    month0 = datetime.date.today().replace(day=1)
    since = time.mktime((month0 - datetime.timedelta(days=1)).replace(day=1).timetuple()) if first else now - 40 * 86400
    if not first and d.get("parse_v", 0) < 2:
        # 1.35.2: صيغ مبالغ كانت تفوت (مثل «ريال سعودى 11»): نعيد قراءة رسايل آخر 40 يوم مرة وحدة.
        # اللي انحسب قبل ما يتكرر (نفس الرقم أو _dupe)
        d["sms_row"] = 0
    d["parse_v"] = 2
    msgs = []
    status = d["status"]
    if st["sms"]:
        try:
            got, last = sms_fetch(d["sms_row"], since, st.get("extra_senders") or [])
            d["sms_row"] = last
            msgs += got
            status["sms"] = {"ok": True, "at": int(now), "found": status.get("sms", {}).get("found", 0) + len(got)}
        except MailError as e:
            status["sms"] = {"ok": False, "error": str(e), "at": int(now)}
        except Exception as e:
            status["sms"] = {"ok": False, "error": "ما قدرت أقرأ الرسائل: %s" % str(e)[:120], "at": int(now)}
    if st["mail"]:
        try:
            win = (now - since) if first else max(now - d["mail_at"], 3600) + 900
            got = spend_mail_fetch(win, st.get("extra_senders") or [])
            known = set(d["tx"]) | set(d.get("seen_mail", []))
            got = [m for m in got if m["id"] not in known]
            d["seen_mail"] = (d.get("seen_mail", []) + [m["id"] for m in got])[-3000:]
            d["mail_at"] = int(now)
            msgs += got
            status["mail"] = {"ok": True, "at": int(now)}
        except MailError as e:
            status["mail"] = {"ok": False, "error": str(e), "at": int(now)}
        except Exception as e:
            status["mail"] = {"ok": False, "error": "ما قدرت أقرأ الإيميل: %s" % str(e)[:120], "at": int(now)}
    # الموديل المحمّل الحين (ما نحمّل موديل ثاني ونطرد موديل المحادثة)، و36 رسالة بالكثير كل مرة عشان الماك ما يثقل.
    # الأقدم من كذا تنقرأ بالتقريب (أسرع بكثير)، وأغلب رسايل البنوك صيغتها ثابتة.
    model = pick_local_model("")
    status["model"] = bool(model)
    msgs.sort(key=lambda m: m["at"], reverse=True)
    new = spend_parse(msgs[:36], model) if msgs else {}
    if len(msgs) > 36:
        new.update(spend_parse(msgs[36:], ""))
    added = []
    for k, tx in sorted(new.items(), key=lambda kv: kv[1]["at"]):
        if k in d["tx"] or _dupe(tx, d["tx"]):
            continue
        d["tx"][k] = tx
        added.append(tx)
        if tx["card"]:
            ck = "%s-%s" % (tx["bank"], tx["card"])
            d["cards"].setdefault(ck, {"bank": tx["bank"], "bank_name": tx["bank_name"], "card": tx["card"], "include": True,
                                       "src": tx["src"]})
    # نخلي آخر 13 شهر بس
    cutoff = now - 400 * 86400
    d["tx"] = {k: v for k, v in d["tx"].items() if v["at"] >= cutoff}
    status["last"] = int(now)
    # التنبيهات (مو أول مرة، عشان ما تجيك عشرات)
    if not first:
        for tx in added:
            _spend_tx_push(uid, d, tx, now)   # كان يرسل للكبيرة بس، فلو رسالة الماك سبقت الجوال ما يجيك شي
        s = spend_summary(d)
        mk = s["month"]
        if st["budget"]:
            for lvl in (80, 100):
                key = "budget-%s-%d" % (mk, lvl)
                if s["total"] >= st["budget"] * lvl / 100 and key not in d["sent"]:
                    d["sent"][key] = int(now)
                    send_push(uid, "وصلت %d٪ من ميزانية الشهر" % lvl,
                              "صرفت %s من %s ريال" % (_money(s["total"]), _money(st["budget"])), {"open": "spend"})
        # حد كل فئة: تنبيه عند 80٪ وعند ما تتعداه
        for x in s.get("limits", []):
            for lvl in (80, 100):
                key = "limit-%s-%s-%d" % (mk, x["name"], lvl)
                if x["spent"] >= x["limit"] * lvl / 100 and key not in d["sent"]:
                    d["sent"][key] = int(now)
                    if lvl == 100:
                        send_push(uid, "تعدّيت حد %s" % x["name"], "صرفت %s من %s ريال" % (_money(x["spent"]), _money(x["limit"])),
                                  {"open": "spend"})
                    else:
                        send_push(uid, "قربت من حد %s" % x["name"], "صرفت %d٪ (%s من %s ريال)، وباقي %d يوم" % (
                            round(x["spent"] / x["limit"] * 100), _money(x["spent"]), _money(x["limit"]), s["days_left"]),
                                  {"open": "spend"})
        # اشتراك يتجدد بكرة
        if st.get("renew", True):
            for sub in spend_subs(d):
                if sub.get("mute"):
                    continue
                due = sub["next"] - now
                key = "renew-%s-%s" % (sub["name"], time.strftime("%Y-%m-%d", time.localtime(sub["next"])))
                if 2 * 86400 + 6 * 3600 <= due <= 3 * 86400 + 18 * 3600 and key not in d["sent"]:
                    d["sent"][key] = int(now)
                    send_push(uid, "%s يتجدد بعد ٣ أيام" % sub["name"], "بـ %s ريال · %s. تبي تلغيه؟ الحين وقته."
                              % (_money(sub["amount"]), time.strftime("%Y-%m-%d", time.localtime(sub["next"]))), {"open": "spend"})
        dt = datetime.datetime.now()
        wk = "week-%s" % dt.strftime("%G-%V")
        if st["weekly"] and dt.weekday() == 4 and dt.hour >= 20 and wk not in d["sent"]:
            d["sent"][wk] = int(now)
            week = sum(t["sar"] * (-1 if t["type"] == "refund" else 1) for t in d["tx"].values()
                       if spend_counted(d, t) and t["at"] >= now - 7 * 86400)
            prev = sum(t["sar"] for t in d["tx"].values() if spend_counted(d, t) and now - 35 * 86400 <= t["at"] < now - 7 * 86400) / 4
            hi = prev and week > prev * 1.3
            send_push(uid, "صرف الأسبوع أعلى من العادة" if hi else "مصروف الأسبوع", "صرفت %s ريال هالأسبوع%s، والشهر %s%s" % (
                _money(week), (" والعادة %s" % _money(prev)) if hi else "", _money(s["total"]),
                (" من %s" % _money(st["budget"])) if st["budget"] else ""), {"open": "spend"})
        d["sent"] = {k: v for k, v in d["sent"].items() if now - v < 60 * 86400}
    _spend_merge_save(uid, d)


_SPEND_EDIT = threading.Lock()


def _spend_merge_save(uid, d):
    """القراءة تاخذ وقت، وأنت ممكن تعدّل بنفس الوقت (تصنيف، بطاقة، إعدادات): تعديلاتك تبقى."""
    with _SPEND_EDIT:
        cur = spend_load(uid)
        d["settings"] = cur["settings"]
        d["cat_rules"] = {**d.get("cat_rules", {}), **cur.get("cat_rules", {})}
        for k, c in cur["cards"].items():
            if k in d["cards"]:
                d["cards"][k].update({x: c[x] for x in ("include", "label") if x in c})
        for k, t in cur["tx"].items():
            if k in d["tx"]:
                d["tx"][k].update({x: t[x] for x in ("category", "excluded", "cat_user", "cat_one") if x in t})
            elif t.get("at", 0) >= time.time() - 400 * 86400 and not _dupe(t, d["tx"]):
                d["tx"][k] = t   # انضافت من الجوال وهذا يقرأ: لا تضيع
        for k, c in cur["cards"].items():
            d["cards"].setdefault(k, c)
        d.setdefault("sent", {}).update({k: v for k, v in cur.get("sent", {}).items() if k not in d["sent"]})
        d["seen_phone"] = list(dict.fromkeys(cur.get("seen_phone", []) + d.get("seen_phone", [])))[-5000:]
        if cur.get("status"):
            d["status"] = {**cur["status"], **d.get("status", {})}
        save(spend_file(uid), d)


def _money(v):
    v = float(v or 0)
    return ("{:,.0f}" if v >= 100 or v == int(v) else "{:,.2f}").format(v)


PAYPAL_CHARGE = re.compile(r"paypal|^\s*pp\s*\*|^\s*pp(?=[a-z]{3,})", re.I)


def spend_paypal_twins(d):
    """شراء بـ PayPal يجي مرتين: إيصال PayPal (فيه اسم المتجر) وخصم البنك (اسمه PAYPAL أو PP…، وفيه المبلغ الحقيقي بالريال).
    نخلي وحدة: اسم المتجر من PayPal والمبلغ من البنك، ونطفي عملية البنك. يرجع True لو غيّر شي."""
    pp = [t for t in d["tx"].values() if t.get("bank") == "paypal" and not t.get("excluded")
          and t.get("type") in SPEND_COUNTED]
    if not pp:
        return False
    changed = False
    for t in pp:
        best = None
        for b in d["tx"].values():
            if b is t or b.get("bank") == "paypal" or b.get("excluded") or b.get("type") not in SPEND_COUNTED:
                continue
            gap = abs(b["at"] - t["at"])
            if gap > 30 * 60:
                continue
            near = abs(b["sar"] - t["sar"]) <= max(1.0, 0.04 * max(b["sar"], t["sar"]))
            looks = bool(PAYPAL_CHARGE.search(b.get("merchant") or "") or PAYPAL_CHARGE.search(b.get("text") or ""))
            # نفس الوقت تقريباً، وخصم البنك باسم PayPal، أو المبلغين متقاربين
            if (looks and gap <= 15 * 60) or near:
                if not best or gap < abs(best["at"] - t["at"]):
                    best = b
        if best:
            if best.get("currency") == "SAR" or not t.get("sar_from_bank"):
                # المبلغ اللي انخصم فعلاً من البنك أصدق من تقدير PayPal
                t["sar"], t["approx"], t["sar_from_bank"] = best["sar"], False, True
            best["excluded"], best["dupe_of"] = True, t["id"]
            changed = True
    return changed


def spend_counted(d, tx):
    if tx["type"] not in SPEND_COUNTED + ("refund",) or tx.get("excluded"):
        return False
    c = d["cards"].get("%s-%s" % (tx["bank"], tx["card"])) if tx["card"] else None
    return not c or c.get("include", True)


def spend_summary(d, month=None):
    today = datetime.date.today()
    if month:
        y, m = [int(x) for x in month.split("-")]
        start = datetime.date(y, m, 1)
    else:
        start = today.replace(day=1)
    nxt = (start + datetime.timedelta(days=32)).replace(day=1)
    current = start == today.replace(day=1)
    end = today + datetime.timedelta(days=1) if current else nxt
    days = (end - start).days
    prev0 = (start - datetime.timedelta(days=1)).replace(day=1)
    prev_end = prev0 + datetime.timedelta(days=days) if current else start
    ts = lambda dd: time.mktime(dd.timetuple())

    def window(a, b):
        return [t for t in d["tx"].values() if ts(a) <= t["at"] < ts(b) and spend_counted(d, t)]
    cur, prev = window(start, end), window(prev0, min(prev_end, start))
    val = lambda t: -t["sar"] if t["type"] == "refund" else t["sar"]
    total = round(sum(val(t) for t in cur), 2)
    ptotal = round(sum(val(t) for t in prev), 2)
    cats, mers, cards = {}, {}, {}
    for t in cur:
        cats[t["category"]] = cats.get(t["category"], 0) + val(t)
        if t["merchant"]:
            mk = t["merchant"]
            x = mers.setdefault(mk, {"name": mk, "amount": 0, "count": 0, "bank": t["bank_name"]})
            x["amount"] += val(t)
            x["count"] += 1
        ck = "%s ••%s" % (t["bank_name"], t["card"]) if t["card"] else t["bank_name"]
        cards[ck] = cards.get(ck, 0) + val(t)
    budget = d["settings"].get("budget") or 0
    change = round((total - ptotal) / ptotal * 100) if ptotal > 50 else None
    out = {"month": start.strftime("%Y-%m"), "current": current, "days": days, "days_left": (nxt - today).days - 1 if current else 0,
           "total": total, "prev": ptotal, "change": change, "budget": budget,
           "cats": [{"name": k, "amount": round(v, 2)} for k, v in sorted(cats.items(), key=lambda kv: -kv[1]) if v > 0],
           "merchants": sorted(({**v, "amount": round(v["amount"], 2)} for v in mers.values()), key=lambda x: -x["amount"])[:8],
           "cards": [{"name": k, "amount": round(v, 2)} for k, v in sorted(cards.items(), key=lambda kv: -kv[1])],
           "count": len(cur),
           "transfers": round(sum(t["sar"] for t in d["tx"].values() if t["type"] == "transfer_out" and ts(start) <= t["at"] < ts(end)), 2),
           "approx": any(t.get("approx") for t in cur)}
    lims = d["settings"].get("limits") or {}
    out["limits"] = [{"name": c, "limit": lim, "spent": round(max(cats.get(c, 0), 0), 2)}
                     for c, lim in sorted(lims.items(), key=lambda kv: SPEND_CATS.index(kv[0]) if kv[0] in SPEND_CATS else 99)]
    warn = None
    if current and budget and total > budget:
        warn = "تجاوزت ميزانية الشهر بـ %s ريال." % _money(total - budget)
    elif current and budget and today.day >= 5 and total / max(today.day, 1) * days > budget * 1.05:
        warn = "بهالمعدل بتتجاوز الميزانية قبل آخر الشهر."
    elif change is not None and change >= 15:
        top = out["cats"][0]["name"] if out["cats"] else ""
        warn = "صرفك أعلى من العادة بـ %d٪%s." % (change, ("، وأغلبه %s" % top) if top else "")
    out["warn"] = warn
    return out


def _sub_key(name):
    return re.sub(r"[\W\d_]+", "", (name or "").lower())[:20]


def spend_subs(d):
    """الاشتراكات: نفس المحل يتكرر كل شهر (أو كل سنة) بمبلغ قريب، أو عملية مصنّفة «اشتراكات»."""
    now = time.time()
    groups = {}
    ignore, mute, cancel = set(d.get("sub_ignore", [])), set(d.get("sub_mute", [])), d.get("sub_cancel", {})
    for t in d["tx"].values():
        if not spend_counted(d, t) or t["type"] == "refund" or not t.get("merchant"):
            continue
        k = _sub_key(t["merchant"])
        if k in ignore:
            continue
        if len(k) >= 3:
            groups.setdefault(k, []).append(t)
    out = []
    for k, ts_ in groups.items():
        ts_.sort(key=lambda t: t["at"])
        last = ts_[-1]
        if now - last["at"] > 400 * 86400 or cancel.get(k, 0) >= last["at"]:
            continue   # قديم، أو قلت «لغيته» بعد آخر خصم (لو انخصم بعدها يرجع)
        near = lambda a, b: abs(a - b) <= max(2, 0.15 * max(a, b))
        gaps = [(b["at"] - a["at"]) / 86400 for a, b in zip(ts_, ts_[1:]) if near(a["sar"], b["sar"])]
        monthly = [g for g in gaps if 25 <= g <= 35]
        yearly = [g for g in gaps if 350 <= g <= 380]
        known = bool(KNOWN_SUBS.search(last["merchant"]))
        mine = any(t.get("cat_user") and t["category"] == "اشتراكات" for t in ts_)   # أنت صنّفته اشتراك
        tagged = last["category"] == "اشتراكات" and (known or mine)
        if not known and not mine:
            # محل عادي (قهوة، مغسلة…) يتكرر بالصدفة: ما يصير اشتراك إلا لو ٣ مرات وأكثر بنفس المبلغ تقريباً وبنفس يوم الشهر
            same = [t for t in ts_ if abs(t["sar"] - last["sar"]) <= max(0.5, 0.02 * last["sar"])]
            mdays = [time.localtime(t["at"]).tm_mday for t in same]
            steady = len(same) >= 3 and max(mdays) - min(mdays) <= 4
            if last["category"] in SUB_NOT or not steady or len(monthly) < 2:
                monthly = []
            if not steady:
                yearly = []
        if monthly and now - last["at"] <= 40 * 86400:
            period, days = "month", sum(monthly) / len(monthly)
        elif yearly and now - last["at"] <= 380 * 86400:
            period, days = "year", 365
        elif tagged and now - last["at"] <= 35 * 86400:
            period, days = "month", 30
        else:
            continue
        nxt = last["at"] + days * 86400
        while nxt < now - 86400:
            nxt += days * 86400
        out.append({"name": last["merchant"], "amount": round(last["sar"], 2), "period": period,
                    "last": int(last["at"]), "next": int(nxt), "new": len(ts_) == 1,
                    "bank": last.get("bank_name", ""), "key": k, "card": str(last.get("card") or "")[-4:],
                    "first": int(ts_[0]["at"]), "mute": k in mute, "domain": sub_domain(d, k, last["merchant"]),
                    "history": [{"at": int(t["at"]), "sar": round(t["sar"], 2)} for t in reversed(ts_[-6:])]})
    out.sort(key=lambda x: x["next"])
    return out[:40]


def spend_public_tx(d, t):
    return {k: t.get(k) for k in ("id", "at", "type", "amount", "currency", "sar", "approx", "merchant", "card", "category",
                                  "bank", "bank_name", "src", "subject")} | {"counted": spend_counted(d, t), "excluded": bool(t.get("excluded"))}


def spend_context(u):
    """للمحادثة: «كم صرفت هالشهر؟». البطاقة تنعرض فوق الرد، والموديل يكتب جملتين بس."""
    d = spend_load(u["id"])
    if not d["settings"]["enabled"] or not d["tx"]:
        return None
    s = spend_summary(d)
    p = spend_summary(d, (datetime.date.today().replace(day=1) - datetime.timedelta(days=1)).strftime("%Y-%m"))
    # المصادر: بنك لكل وحدة (الشارات باسم البنك)
    banks = {}
    for t in d["tx"].values():
        if spend_counted(d, t) and t["at"] >= time.mktime(datetime.date.today().replace(day=1).timetuple()):
            b = banks.setdefault(t["bank_name"], {"name": t["bank_name"], "src": t["src"], "count": 0, "amount": 0})
            b["count"] += 1
            b["amount"] += t["sar"]
    sources = [{"title": b["name"], "kind": "bank",
                "subject": "%d عملية هالشهر" % b["count"], "note": "المجموع %s ريال" % _money(b["amount"]),
                "account": "الإيميل" if b["src"] == "mail" else "رسايل SMS"} for b in sorted(banks.values(), key=lambda x: -x["amount"])]
    lines = ["الشهر الحالي (%s، %d يوم): المجموع %s ريال من %d عملية." % (s["month"], s["days"], _money(s["total"]), s["count"])]
    if s["change"] is not None:
        lines.append("نفس الفترة من الشهر اللي فات: %s ريال (%+d٪)." % (_money(s["prev"]), s["change"]))
    if s["budget"]:
        lines.append("الميزانية %s ريال، باقي %d يوم." % (_money(s["budget"]), s["days_left"]))
    lines.append("التصنيفات: " + "، ".join("%s %s" % (c["name"], _money(c["amount"])) for c in s["cats"]))
    lines.append("أكثر المتاجر: " + "، ".join("%s %s (%d مرة، %s)" % (m["name"], _money(m["amount"]), m["count"], m["bank"]) for m in s["merchants"][:6]))
    lines.append("حسب البطاقة: " + "، ".join("%s %s" % (c["name"], _money(c["amount"])) for c in s["cards"]))
    lines.append("الشهر اللي فات كامل (%s): %s ريال، أكثر شي %s." % (p["month"], _money(p["total"]), "، ".join(c["name"] for c in p["cats"][:3])))
    if s["transfers"]:
        lines.append("حوالات طالعة (ما تنحسب في المصروف): %s ريال." % _money(s["transfers"]))
    subs = spend_subs(d)
    if subs:
        lines.append("الاشتراكات: " + "، ".join("%s %s%s (التجديد %s)" % (
            x["name"], _money(x["amount"]), " بالسنة" if x["period"] == "year" else "",
            time.strftime("%m-%d", time.localtime(x["next"]))) for x in subs[:12]))
    for x in s.get("limits", []):
        lines.append("حد %s: %s من %s ريال." % (x["name"], _money(x["spent"]), _money(x["limit"])))
    if subs:
        mon = subs_month(subs)
        if mon:
            lines.append("تجديدات هالشهر بالترتيب: " + "، ".join("يوم %d %s %s ريال (%s)" % (
                m["day"], m["name"], _money(m["amount"]), "انخصم" if m["paid"] else "جاي") for m in mon) +
                ". المجموع %s ريال، الباقي %s ريال." % (_money(sum(m["amount"] for m in mon)),
                                                     _money(sum(m["amount"] for m in mon if not m["paid"]))))
    elif d["tx"]:
        lines.append("الاشتراكات: ما لقيت اشتراكات متكررة في رسايل البنوك.")
    return {"summary": {k: s[k] for k in ("month", "days", "days_left", "total", "prev", "change", "budget", "cats", "warn", "count")},
            "text": "\n".join(lines), "sources": sources}


def ships_context(u):
    """للمحادثة: «وين شحنتي؟». الشحنات الماشية والواصلة قريب، كنص للموديل بدون مصادر."""
    ships = ships_public(load(_mem_file(u["id"], "shipments"), []))
    if not ships:
        lines = ["ما فيه شحنات ماشية الحين (من الإيميل ورسايل شركات الشحن)."]
    else:
        lines = []
        for x in ships[:10]:
            bits = [x.get("vendor") or x.get("carrier") or "شحنة"]
            if x.get("carrier") and x.get("carrier") != bits[0]: bits.append("مع " + x["carrier"])
            bits.append("الحالة: " + (x.get("status") or "ما فيه تحديث"))
            if x.get("event"): bits.append("آخر حدث: " + x["event"][:120])
            if x.get("eta"): bits.append("الوصول المتوقع: " + x["eta"])
            if x.get("tracking"): bits.append("رقم التتبع " + x["tracking"])
            lines.append("- " + "، ".join(bits))
    return {"id": "", "name": "شحناتك",
            "instructions": ("هذي شحنات المستخدم من إيميلاته ورسايل شركات الشحن (أنت تقرأ بس). جاوب على سؤاله منها مباشرة "
                             "بجمل قصيرة، وما تقول إنك داخل مشروع. لو ما فيها اللي يسأل عنه، قل ما لقيتها.\n" + "\n".join(lines)),
            "chunks": []}


def spend_worker():
    while True:
        time.sleep(600)
        for u in load(USERS, {"users": []})["users"]:
            if u.get("role") != "owner":
                continue
            try:
                spend_tick(u["id"])
            except Exception as e:
                sys.stderr.write("spend: %s\n" % e)


# ── السفر والتشيك إن: متصفح مخفي في الماك (Playwright) يمشّيه Claude خطوة خطوة ──
# - للمالك بس. بيانات الجوازات في travel.json (600) على الماك، وما ترجع للتطبيق إلا مخفية.
# - الموديل ما يشوف رقم الجواز: يكتب {{p1_passport_number}} والبوابة تبدّلها وقت الكتابة.
# - الدفع مقفول: أي زر دفع أو خانة بطاقة يوقف، والموديل يسألك. ما يدفع أبداً.
TRAVEL_FILE = os.path.join(HOME, "travel.json")
CHECKIN_DIR = os.path.join(HOME, "checkin")
BROWSER_PY = os.path.expanduser("~/Library/Application Support/Mosaadi-Browser/venv/bin/python")
AIRLINES = {
    "SV": {"name": "الخطوط السعودية", "url": "https://www.saudia.com/", "domains": ("saudia.com",), "open_h": 48},
    "RX": {"name": "طيران الرياض", "url": "https://www.riyadhair.com/", "domains": ("riyadhair.com",), "open_h": 24},
    "QR": {"name": "القطرية", "url": "https://www.qatarairways.com/", "domains": ("qatarairways.com",), "open_h": 48},
}
CHECKIN_MODEL = "claude-sonnet-5-5"
CHECKIN_JOBS = {}
CHECKIN_LOCK = threading.Lock()
CHECKIN_MAX_STEPS = 70
CHECKIN_MAX_SEC = 25 * 60
CHECKIN_WAIT = 15 * 60          # كم ينتظر الرمز أو جوابك
PAX_FIELDS = ("first", "last", "passport", "expiry", "nationality", "dob", "gender")
PNR_RE = re.compile(r"^[A-Z0-9]{5,8}$|^\d{13,14}$")

BROWSER_SCRIPT = r'''
import sys, os, json, base64, re
from playwright.sync_api import sync_playwright
OUT = sys.argv[1]
PAY = re.compile(r"(\bpay\b|pay now|purchase|\bbuy\b|checkout|proceed to payment|place order|complete payment|ادفع|الدفع|شراء|اشتر)", re.I)
CARD = re.compile(r"(cc-|card|cvv|cvc|csc|expir|cardholder|iban|بطاقة)", re.I)
MARK = r"""() => {
  document.querySelectorAll('[data-mos-id]').forEach(e => e.removeAttribute('data-mos-id'));
  document.querySelectorAll('.__mos_lbl').forEach(e => e.remove());
  const sel = 'a,button,input,select,textarea,label,summary,[role=button],[role=link],[role=option],[role=radio],[role=checkbox],[role=tab],[role=menuitem],[role=combobox],[role=switch],[onclick],[tabindex]:not([tabindex="-1"])';
  const out = []; let n = 0;
  for (const e of document.querySelectorAll(sel)) {
    const r = e.getBoundingClientRect();
    if (r.width < 4 || r.height < 4 || r.bottom < 0 || r.right < 0 || r.top > innerHeight || r.left > innerWidth) continue;
    const st = getComputedStyle(e);
    if (st.visibility === 'hidden' || st.display === 'none' || +st.opacity === 0) continue;
    const cx = Math.min(Math.max(r.left + r.width / 2, 0), innerWidth - 1), cy = Math.min(Math.max(r.top + r.height / 2, 0), innerHeight - 1);
    const top = document.elementFromPoint(cx, cy);
    if (top && !(e === top || e.contains(top) || top.contains(e)) && e.tagName !== 'INPUT') continue;
    if (n >= 160) break;
    n++; e.setAttribute('data-mos-id', String(n));
    const t = (e.getAttribute('aria-label') || e.innerText || e.placeholder || e.title || e.getAttribute('alt') || '').replace(/\s+/g, ' ').trim().slice(0, 70);
    const o = {id: n, tag: e.tagName.toLowerCase() + (e.type ? ':' + e.type : '') + (e.getAttribute('role') ? '[' + e.getAttribute('role') + ']' : ''), text: t, x: Math.round(cx), y: Math.round(cy)};
    if (e.checked || e.getAttribute('aria-checked') === 'true' || e.getAttribute('aria-selected') === 'true') o.selected = true;
    if (e.disabled || e.getAttribute('aria-disabled') === 'true') o.disabled = true;
    if (e.tagName === 'INPUT' || e.tagName === 'TEXTAREA') o.value = e.type === 'password' ? '***' : (e.value || '').slice(0, 40);
    if (e.tagName === 'SELECT') o.value = (e.options[e.selectedIndex] || {}).text || '';
    out.push(o);
    const l = document.createElement('div'); l.className = '__mos_lbl'; l.textContent = n;
    l.style.cssText = 'position:fixed;left:' + Math.max(r.left, 0) + 'px;top:' + Math.max(r.top - 13, 0) + 'px;background:#d1123f;color:#fff;font:bold 11px/13px monospace;padding:0 3px;z-index:2147483647;pointer-events:none;border-radius:3px';
    document.documentElement.appendChild(l);
  }
  return out;
}"""
UNMARK = "() => document.querySelectorAll('.__mos_lbl').forEach(e => e.remove())"
ATTRS = "e => [e.getAttribute('autocomplete'), e.name, e.id, e.placeholder, e.getAttribute('aria-label')].join(' ')"
TEXT = "e => (e.innerText || e.value || e.getAttribute('aria-label') || '').slice(0, 120)"

def main():
    pw = sync_playwright().start()
    br = pw.chromium.launch(headless=True, args=["--disable-blink-features=AutomationControlled"])
    ctx = br.new_context(viewport={"width": 1280, "height": 900}, locale="en-US", timezone_id="Asia/Riyadh", accept_downloads=True,
                         user_agent="Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36")
    st = {"page": None, "dl": []}
    def save_dl(d):
        name = re.sub(r"[^A-Za-z0-9._-]", "_", os.path.basename(d.suggested_filename or "file"))[:60] or "file"
        p = os.path.join(OUT, "dl-" + name)
        try:
            d.save_as(p); st["dl"].append(p)
        except Exception:
            pass
    def hook(p):
        p.on("download", save_dl); st["page"] = p
    ctx.on("page", hook)
    hook(ctx.new_page())
    def settle(pg):
        try:
            pg.wait_for_load_state("domcontentloaded", timeout=15000)
            pg.wait_for_load_state("networkidle", timeout=5000)
        except Exception:
            pass
        pg.wait_for_timeout(700)
    def target(pg, c):
        return pg.locator('[data-mos-id="%d"]' % int(c["id"])).first if c.get("id") else None
    for line in sys.stdin:
        try:
            c = json.loads(line)
        except ValueError:
            continue
        pg = st["page"]
        try:
            op = c.get("op")
            if op == "goto":
                pg.goto(c["url"], wait_until="domcontentloaded", timeout=45000); res = {"ok": True}
            elif op == "state":
                settle(pg)
                clean = os.path.join(OUT, c["file"])
                pg.screenshot(path=clean, type="jpeg", quality=70)
                els = pg.evaluate(MARK)
                shot = base64.b64encode(pg.screenshot(type="jpeg", quality=55)).decode()
                pg.evaluate(UNMARK)
                res = {"url": pg.url, "title": pg.title()[:120], "elements": els, "shot": shot, "downloads": st["dl"]}
            elif op == "click":
                t = target(pg, c)
                if t is not None:
                    label = t.evaluate(TEXT)
                else:
                    label = pg.evaluate("([x, y]) => { const e = document.elementFromPoint(x, y); return e ? (e.innerText || e.value || e.getAttribute('aria-label') || '').slice(0, 120) : '' }", [c["x"], c["y"]])
                if PAY.search(label or ""):
                    res = {"error": "blocked_pay", "label": label}
                else:
                    if t is not None:
                        t.click(timeout=8000)
                    else:
                        pg.mouse.click(c["x"], c["y"])
                    res = {"ok": True}
            elif op == "type":
                t = target(pg, c)
                attrs = t.evaluate(ATTRS) if t is not None else pg.evaluate("() => { const e = document.activeElement; return e ? [e.getAttribute('autocomplete'), e.name, e.id, e.placeholder, e.getAttribute('aria-label')].join(' ') : '' }")
                if CARD.search(attrs or ""):
                    res = {"error": "blocked_card"}
                else:
                    if t is not None:
                        t.click(timeout=8000)
                        try:
                            t.fill(c["text"], timeout=5000)
                        except Exception:
                            pg.keyboard.press("Meta+A"); pg.keyboard.type(c["text"], delay=40)
                    else:
                        pg.keyboard.type(c["text"], delay=40)
                    if c.get("enter"):
                        pg.keyboard.press("Enter")
                    res = {"ok": True}
            elif op == "select":
                target(pg, c).select_option(label=c["option"], timeout=8000); res = {"ok": True}
            elif op == "key":
                pg.keyboard.press(c["key"]); res = {"ok": True}
            elif op == "scroll":
                pg.mouse.wheel(0, int(c.get("dy", 600))); res = {"ok": True}
            elif op == "wait":
                pg.wait_for_timeout(int(min(float(c.get("s", 2)), 10) * 1000)); res = {"ok": True}
            elif op == "back":
                pg.go_back(timeout=20000); res = {"ok": True}
            elif op == "pdf":
                p = os.path.join(OUT, "page.pdf")
                pg.emulate_media(media="screen")
                pg.pdf(path=p, print_background=True, width="1280px"); res = {"ok": True, "path": p}
            elif op == "close":
                res = {"ok": True}
            else:
                res = {"error": "unknown op"}
        except Exception as e:
            res = {"error": str(e).splitlines()[0][:300]}
        sys.stdout.write(json.dumps(res) + "\n"); sys.stdout.flush()
        if c.get("op") == "close":
            break
    try:
        br.close(); pw.stop()
    except Exception:
        pass
main()
'''


class CheckinStop(Exception):
    pass


class Browser:
    def __init__(self, out):
        self.log = open(os.path.join(out, "browser.log"), "w")
        self.p = subprocess.Popen([BROWSER_PY, "-I", "-c", BROWSER_SCRIPT, out], stdin=subprocess.PIPE,
                                  stdout=subprocess.PIPE, stderr=self.log, text=True, bufsize=1)

    def cmd(self, op, timeout=90, **kw):
        if self.p.poll() is not None:
            raise RuntimeError("المتصفح قفل")
        self.p.stdin.write(json.dumps(dict(kw, op=op)) + "\n")
        self.p.stdin.flush()
        r, _, _ = select.select([self.p.stdout], [], [], timeout)
        if not r:
            raise RuntimeError("المتصفح ما رد")
        line = self.p.stdout.readline()
        if not line:
            raise RuntimeError("المتصفح قفل")
        return json.loads(line)

    def close(self):
        try:
            self.cmd("close", timeout=10)
        except Exception:
            pass
        try:
            self.p.kill()
        except Exception:
            pass
        self.log.close()


def travel_load():
    d = load(TRAVEL_FILE, {})
    d.setdefault("airlines", {})
    for k in AIRLINES:
        d["airlines"].setdefault(k, {"member": ""})
    d.setdefault("passengers", [])
    d.setdefault("contact", {"email": "", "phone": ""})
    d.setdefault("seat", "window")
    d.setdefault("auto", False)
    return d


def travel_public(d):
    pax = []
    for p in d["passengers"]:
        x = {k: p.get(k, "") for k in ("id", "label", "first", "last", "expiry", "nationality", "dob", "gender")}
        pp = p.get("passport", "")
        x["passport"] = ("•••" + pp[-3:]) if pp else ""
        pax.append(x)
    return {"airlines": [{"code": k, "name": v["name"], "member": d["airlines"][k].get("member", ""), "open_h": v["open_h"]}
                         for k, v in AIRLINES.items()],
            "passengers": pax, "contact": d["contact"], "seat": d["seat"], "auto": d["auto"]}


def clean_passenger(p, old=None):
    old = old or {}
    x = {"id": old.get("id") or secrets.token_hex(4)}
    x["label"] = _norm(str(p.get("label", old.get("label", ""))))[:30]
    for k in PAX_FIELDS:
        v = p.get(k)
        if k == "passport" and not v:
            v = old.get("passport", "")   # فاضي = خله زي ما هو
        x[k] = re.sub(r"\s+", " ", str(v if v is not None else old.get(k, ""))).strip()[:40]
    x["passport"] = re.sub(r"[^A-Za-z0-9]", "", x["passport"]).upper()[:12]
    x["first"], x["last"] = x["first"].upper(), x["last"].upper()
    for k in ("expiry", "dob"):
        if x[k] and not re.match(r"^\d{4}-\d{2}-\d{2}$", x[k]):
            x[k] = ""
    x["gender"] = x["gender"].upper()[:1] if x["gender"].upper()[:1] in ("M", "F") else ""
    if not x["label"]:
        x["label"] = (x["first"].title() or "راكب")[:30]
    return x


def airline_of(flight):
    code = re.sub(r"[^A-Z0-9]", "", str(flight or "").upper())[:2]
    return code if code in AIRLINES else ""


def checkin_dir(jid):
    return os.path.join(CHECKIN_DIR, re.sub(r"[^a-f0-9]", "", jid))


def checkin_save(job):
    x = {k: v for k, v in job.items() if k not in ("event", "answer", "vars", "key")}
    try:
        save(os.path.join(checkin_dir(job["id"]), "job.json"), x)
    except OSError:
        pass


def checkin_public(job):
    files = []
    d = checkin_dir(job["id"])
    for n in ("boarding.pdf", "boarding.pkpass"):
        if os.path.exists(os.path.join(d, n)):
            files.append(n)
    return {k: job.get(k) for k in ("id", "airline", "airline_name", "title", "pnr", "seat", "status", "steps", "question",
                                    "result", "error", "started", "finished", "booking")} | {"files": files}


def checkin_get(jid):
    with CHECKIN_LOCK:
        j = CHECKIN_JOBS.get(jid)
    if j:
        return j
    j = load(os.path.join(checkin_dir(jid), "job.json"), None) if re.match(r"^[a-f0-9]{8,16}$", jid or "") else None
    if j and j.get("status") in ("running", "need_otp", "need_input", "need_pick"):
        j.update(status="failed", error="البوابة رجعت تشتغل وهو في النص", question=None)
    return j


def checkin_recent(n=8):
    out = []
    try:
        names = sorted(os.listdir(CHECKIN_DIR), key=lambda x: -os.path.getmtime(os.path.join(CHECKIN_DIR, x)))[:n]
    except OSError:
        names = []
    for name in names:
        j = checkin_get(name)
        if j:
            out.append(checkin_public(j))
    return out


def checkin_cleanup():
    try:
        for name in os.listdir(CHECKIN_DIR):
            p = os.path.join(CHECKIN_DIR, name)
            if time.time() - os.path.getmtime(p) > 30 * 86400 and name not in CHECKIN_JOBS:
                shutil.rmtree(p, ignore_errors=True)
    except OSError:
        pass


def claude_messages(key, body, timeout=180):
    url = load(CONFIG, {}).get("claude_api", CLAUDE_API).rstrip("/") + "/v1/messages"
    for attempt in range(3):
        req = urllib.request.Request(url, data=json.dumps(body).encode(), method="POST",
                                     headers={"x-api-key": key, "anthropic-version": "2023-06-01", "content-type": "application/json"})
        try:
            with urllib.request.urlopen(req, timeout=timeout) as r:
                return json.loads(r.read())
        except urllib.error.HTTPError as e:
            try:
                msg = json.loads(e.read()).get("error", {}).get("message", "")
            except Exception:
                msg = ""
            if e.code in (429, 500, 502, 503, 529) and attempt < 2:
                time.sleep(15 * (attempt + 1))
                continue
            raise RuntimeError("Claude رفض (%s) %s" % (e.code, msg[:160]))


CHECKIN_TOOLS = [
    {"name": "click", "description": "Click an element by its red label number, or at x,y (CSS pixels of the screenshot) when it has no label (seat maps).",
     "input_schema": {"type": "object", "properties": {"id": {"type": "integer"}, "x": {"type": "integer"}, "y": {"type": "integer"},
                                                       "note": {"type": "string"}}, "required": ["note"]}},
    {"name": "type", "description": "Type into an input (by label number, or the focused one). Use {{variable}} placeholders for traveller data, never invent values.",
     "input_schema": {"type": "object", "properties": {"id": {"type": "integer"}, "text": {"type": "string"}, "enter": {"type": "boolean"},
                                                       "note": {"type": "string"}}, "required": ["text", "note"]}},
    {"name": "select", "description": "Choose an option of a native <select> by its visible text.",
     "input_schema": {"type": "object", "properties": {"id": {"type": "integer"}, "option": {"type": "string"}, "note": {"type": "string"}},
                      "required": ["id", "option", "note"]}},
    {"name": "key", "description": "Press a key: Enter, Tab, Escape, ArrowDown, ArrowUp, Backspace.",
     "input_schema": {"type": "object", "properties": {"key": {"type": "string"}, "note": {"type": "string"}}, "required": ["key", "note"]}},
    {"name": "scroll", "description": "Scroll the page. dy positive = down.",
     "input_schema": {"type": "object", "properties": {"dy": {"type": "integer"}, "note": {"type": "string"}}, "required": ["dy", "note"]}},
    {"name": "wait", "description": "Wait up to 10 seconds for the page.",
     "input_schema": {"type": "object", "properties": {"seconds": {"type": "number"}, "note": {"type": "string"}}, "required": ["seconds", "note"]}},
    {"name": "goto", "description": "Open a URL on the airline's own website only.",
     "input_schema": {"type": "object", "properties": {"url": {"type": "string"}, "note": {"type": "string"}}, "required": ["url", "note"]}},
    {"name": "back", "description": "Browser back.", "input_schema": {"type": "object", "properties": {"note": {"type": "string"}}, "required": ["note"]}},
    {"name": "ask_otp", "description": "The site sent a verification code to the traveller (SMS/email). Ask the user for it; then type {{otp}}.",
     "input_schema": {"type": "object", "properties": {"prompt": {"type": "string"}}, "required": ["prompt"]}},
    {"name": "ask_user", "description": "Ask the user to decide (paid seat, extra fee, missing data, unclear choice). Short Saudi Arabic question with 2-3 options.",
     "input_schema": {"type": "object", "properties": {"question": {"type": "string"}, "options": {"type": "array", "items": {"type": "string"}}},
                      "required": ["question", "options"]}},
    {"name": "finish", "description": "Check-in is complete and the boarding pass is shown or downloaded.",
     "input_schema": {"type": "object", "properties": {
         "summary": {"type": "string"}, "seat": {"type": "string"}, "seat_type": {"type": "string", "enum": ["window", "aisle", "middle", ""]},
         "flight": {"type": "string"}, "origin": {"type": "string"}, "destination": {"type": "string"}, "date": {"type": "string"},
         "boarding_time": {"type": "string"}, "gate": {"type": "string"}, "group": {"type": "string"}, "passengers": {"type": "string"}},
         "required": ["summary"]}},
    {"name": "fail", "description": "Stop: check-in is not possible online (not open yet, closed, must be done at the airport, blocked).",
     "input_schema": {"type": "object", "properties": {"reason": {"type": "string"}}, "required": ["reason"]}},
]

CHECKIN_SYSTEM = """You operate a real web browser to do ONLINE CHECK-IN on {airline} ({url}) for the user.
Booking reference: {{{{pnr}}}}. Surname for lookup: {{{{last_name}}}}. Seat wish: {seat}.
Travellers on file (data is hidden; type the placeholders, they are filled in for you):
{pax}
Other placeholders: {extra}

Each turn you get a screenshot with red numbered labels and a list of those elements. Use ONE tool per turn.
Rules:
- Stay on the airline's site. Accept or close cookie banners. Prefer English pages.
- Seat: "window" = pick a FREE window seat (A or F/K style letters at the edge) if available; "aisle" = free aisle seat; "keep" = do not change. Never pick a seat that costs money.
- NEVER pay or enter card details. Any fee, paid seat, paid bag or upsell: decline it, and if you cannot continue without paying, call ask_user.
- Declarations/dangerous goods confirmations: accept them (they are standard).
- Passport/APIS forms: use the placeholders. If a value is missing (placeholder not listed), call ask_user.
- If the site sends a verification code, call ask_otp, then type {{{{otp}}}}.
- When the boarding pass is shown, click its download/"PDF"/"Apple Wallet" button if there is one, then call finish with the details you can read.
- If online check-in is not open yet or not possible, call fail with the reason.
- Write every "note" as a very short Saudi Arabic phrase (what you are doing), e.g. «أدخل رقم الحجز».
- ask_user/ask_otp/fail texts: short Saudi Arabic."""


def checkin_vars(d, airline, pnr, last, pax_ids):
    pax = [p for p in d["passengers"] if p["id"] in pax_ids] or d["passengers"][:1]
    v = {"pnr": pnr, "last_name": last or (pax[0]["last"] if pax else "")}
    if d["contact"].get("email"):
        v["email"] = d["contact"]["email"]
    if d["contact"].get("phone"):
        v["phone"] = d["contact"]["phone"]
    if d["airlines"].get(airline, {}).get("member"):
        v["member_number"] = d["airlines"][airline]["member"]
    for i, p in enumerate(pax, 1):
        for k, name in (("first", "first_name"), ("last", "last_name"), ("passport", "passport_number"), ("expiry", "passport_expiry"),
                        ("nationality", "nationality"), ("dob", "birth_date"), ("gender", "gender")):
            if p.get(k):
                v["p%d_%s" % (i, name)] = p[k]
    return v, pax


def fill_vars(text, v):
    return re.sub(r"\{\{\s*([a-z0-9_]+)\s*\}\}", lambda m: v.get(m.group(1), m.group(0)), text)


def checkin_step(job, text, shot=None):
    job["steps"].append({"t": _norm(str(text))[:120], "shot": shot, "at": int(time.time())})
    job["steps"] = job["steps"][-80:]
    checkin_save(job)


def checkin_wait(job, kind, text, options=None):
    job.update(status="need_otp" if kind == "otp" else "need_input",
               question={"kind": kind, "text": _norm(text)[:200], "options": [str(o)[:40] for o in (options or [])][:4]},
               answer=None)
    job["event"].clear()
    checkin_save(job)
    send_push(job["uid"], "التشيك إن يحتاجك", job["question"]["text"], {"open": "checkin", "checkin": job["id"]})
    job["event"].wait(CHECKIN_WAIT)
    if job.get("stop"):
        raise CheckinStop()
    ans = job.get("answer")
    job.update(status="running", question=None, answer=None)
    if not ans:
        raise RuntimeError("ما وصلني رد منك خلال ربع ساعة، وقفت.")
    return ans


def checkin_start(uid, airline, pnr, last, seat, pax_ids, booking=None, title=""):
    if not os.path.exists(BROWSER_PY):
        raise ValueError("المتصفح مو مركّب على الماك. شغّل: bash mac-setup/browser/install-browser.sh")
    u = find_user_by_id(uid) or {}
    key = u.get("claude_key") or shared_claude_key()
    if not key:
        raise ValueError("التشيك إن يحتاج مفتاح Claude في البوابة.")
    with CHECKIN_LOCK:
        if any(j["status"] in ("running", "need_otp", "need_input", "need_pick") for j in CHECKIN_JOBS.values()):
            raise ValueError("فيه شغل بالمتصفح الحين (تشيك إن أو حجز). استنى يخلص.")
    os.makedirs(CHECKIN_DIR, exist_ok=True)
    checkin_cleanup()
    jid = secrets.token_hex(5)
    os.makedirs(checkin_dir(jid), exist_ok=True)
    d = travel_load()
    v, pax = checkin_vars(d, airline, pnr, last, pax_ids)
    if not v.get("last_name"):
        raise ValueError("أحتاج اسم العائلة. أضف راكب في إعدادات السفر أو اكتبه.")
    job = {"id": jid, "uid": uid, "airline": airline, "airline_name": AIRLINES[airline]["name"], "pnr": pnr, "seat": seat,
           "title": title or "%s · %s" % (AIRLINES[airline]["name"], pnr), "status": "running", "steps": [], "question": None,
           "result": None, "error": None, "started": int(time.time()), "finished": None, "booking": booking,
           "pax": [p["id"] for p in pax], "event": threading.Event(), "answer": None, "vars": v, "key": key}
    with CHECKIN_LOCK:
        CHECKIN_JOBS[jid] = job
    checkin_save(job)
    threading.Thread(target=checkin_run, args=(job,), daemon=True).start()
    return job


def _trim_images(messages, keep=2):
    seen = 0
    for m in reversed(messages):
        if m["role"] != "user" or not isinstance(m["content"], list):
            continue
        for block in m["content"]:
            if block.get("type") != "tool_result" or not isinstance(block.get("content"), list):
                continue
            if any(c.get("type") == "image" for c in block["content"]):
                seen += 1
                if seen > keep:
                    block["content"] = [c for c in block["content"] if c.get("type") != "image"] + [{"type": "text", "text": "(old screenshot removed)"}]


def checkin_run(job):
    out = checkin_dir(job["id"])
    br = None
    try:
        br = Browser(out)
        _checkin_loop(job, br, out)
    except CheckinStop:
        job.update(status="stopped", error="وقّفته")
    except Exception as e:
        job.update(status="failed", error=str(e)[:300])
        send_push(job["uid"], "التشيك إن ما كمل", "%s: %s" % (job["title"], job["error"]), {"open": "checkin", "checkin": job["id"]})
    finally:
        if br:
            br.close()
        job.update(finished=int(time.time()), question=None)
        job.pop("key", None)
        checkin_save(job)
        with CHECKIN_LOCK:
            CHECKIN_JOBS.pop(job["id"], None)


def _checkin_loop(job, br, out):
    al = AIRLINES[job["airline"]]
    v = job["vars"]
    secrets_ = sorted({val for k, val in v.items() if k.endswith(("passport_number", "birth_date", "phone", "member_number"))}, key=len, reverse=True)
    pax_lines = "\n".join("- traveller %d: %s %s → {{p%d_first_name}} {{p%d_last_name}}%s" % (
        i, p.get("first", ""), p.get("last", ""), i, i,
        "".join(" {{p%d_%s}}" % (i, f) for f in ("passport_number", "passport_expiry", "nationality", "birth_date", "gender") if v.get("p%d_%s" % (i, f))))
        for i, p in enumerate([p for p in travel_load()["passengers"] if p["id"] in job["pax"]], 1)) or "- (none saved)"
    extra = " ".join("{{%s}}" % k for k in ("email", "phone", "member_number") if v.get(k)) or "(none)"
    system = CHECKIN_SYSTEM.format(airline=al["name"] + " (" + job["airline"] + ")", url=al["url"],
                                   seat={"window": "window", "aisle": "aisle"}.get(job["seat"], "keep"), pax=pax_lines, extra=extra)
    model = load(CONFIG, {}).get("checkin_model") or CHECKIN_MODEL
    checkin_step(job, "أفتح موقع %s" % al["name"])
    r = br.cmd("goto", url=al["url"])
    if r.get("error"):
        raise RuntimeError("ما فتح الموقع: %s" % r["error"])
    n = 0

    def state(note=None):
        nonlocal n
        n += 1
        s = br.cmd("state", file="step-%d.jpg" % n, timeout=60)
        if s.get("error"):
            return [{"type": "text", "text": "state error: " + s["error"]}], None
        if note is not None:
            checkin_step(job, note, "step-%d.jpg" % n)
        els = json.dumps(s.get("elements", []), ensure_ascii=False)
        for sec in secrets_:
            els = els.replace(sec, "***")
        txt = "URL: %s\nTitle: %s\nDownloads so far: %d\nElements: %s" % (s.get("url"), s.get("title"), len(s.get("downloads", [])), els[:14000])
        return [{"type": "image", "source": {"type": "base64", "media_type": "image/jpeg", "data": s["shot"]}},
                {"type": "text", "text": txt}], s

    content, _ = state()
    messages = [{"role": "user", "content": content + [{"type": "text", "text": "Start the online check-in."}]}]
    deadline = time.time() + CHECKIN_MAX_SEC
    for _ in range(CHECKIN_MAX_STEPS):
        if job.get("stop"):
            raise CheckinStop()
        if time.time() > deadline:
            raise RuntimeError("طوّل أكثر من 25 دقيقة، وقفت.")
        resp = claude_messages(job["key"], {"model": model, "max_tokens": 1024, "system": system, "tools": CHECKIN_TOOLS,
                                            "messages": messages})
        blocks = resp.get("content", [])
        messages.append({"role": "assistant", "content": blocks})
        uses = [b for b in blocks if b.get("type") == "tool_use"]
        if not uses:
            messages.append({"role": "user", "content": [{"type": "text", "text": "Use one of the tools."}]})
            continue
        results = []
        for i, b in enumerate(uses):
            name, a = b["name"], b.get("input") or {}
            last = i == len(uses) - 1
            note = a.get("note") or ""
            msg = "ok"
            if name in ("click", "type", "select", "key", "scroll", "wait", "goto", "back"):
                if name == "goto":
                    host = urllib.parse.urlsplit(str(a.get("url", ""))).hostname or ""
                    if not any(host == dmn or host.endswith("." + dmn) for dmn in al["domains"]):
                        r = {"error": "only the airline's own site is allowed"}
                    else:
                        r = br.cmd("goto", url=a["url"])
                elif name == "type":
                    r = br.cmd("type", id=a.get("id"), text=fill_vars(str(a.get("text", "")), v), enter=bool(a.get("enter")))
                elif name == "click":
                    r = br.cmd("click", id=a.get("id"), x=a.get("x", 0), y=a.get("y", 0))
                elif name == "select":
                    r = br.cmd("select", id=a.get("id"), option=fill_vars(str(a.get("option", "")), v))
                elif name == "key":
                    k = str(a.get("key", ""))
                    r = br.cmd("key", key=k) if k in ("Enter", "Tab", "Escape", "ArrowDown", "ArrowUp", "Backspace") else {"error": "key not allowed"}
                elif name == "scroll":
                    r = br.cmd("scroll", dy=int(a.get("dy", 600)))
                elif name == "wait":
                    r = br.cmd("wait", s=a.get("seconds", 2), timeout=20)
                else:
                    r = br.cmd("back")
                if r.get("error") == "blocked_pay":
                    msg = "BLOCKED: that is a payment button (%s). Payments are never allowed. Find the free option or call ask_user." % r.get("label", "")
                    checkin_step(job, "وقفت عند زر دفع وما ضغطته")
                    note = ""
                elif r.get("error") == "blocked_card":
                    msg = "BLOCKED: card/payment fields are never filled. Call ask_user."
                    checkin_step(job, "ما عبّيت خانة بطاقة")
                    note = ""
                elif r.get("error"):
                    msg = "error: " + r["error"]
            elif name == "ask_otp":
                checkin_step(job, "الموقع طلب رمز تحقق")
                code = re.sub(r"\D", "", checkin_wait(job, "otp", a.get("prompt") or "الموقع أرسل رمز لجوالك"))[:10]
                v["otp"] = code
                checkin_step(job, "وصلني الرمز")
                msg = "The user gave the code. Type {{otp}} now."
            elif name == "ask_user":
                ans = checkin_wait(job, "choice", a.get("question", ""), a.get("options") or [])
                checkin_step(job, "اخترت: %s" % ans)
                msg = "User answered: " + ans
            elif name == "fail":
                raise RuntimeError(_norm(a.get("reason", "ما قدرت أكمل"))[:200])
            elif name == "finish":
                checkin_finish(job, br, out, a)
                return
            if last:
                content, _ = state(note or None)
                results.append({"type": "tool_result", "tool_use_id": b["id"], "content": [{"type": "text", "text": msg}] + content})
            else:
                results.append({"type": "tool_result", "tool_use_id": b["id"], "content": msg})
        messages.append({"role": "user", "content": results})
        _trim_images(messages)
    raise RuntimeError("خطوات كثيرة وما خلص. جرّب بنفسك من التطبيق حقهم.")


def checkin_finish(job, br, out, a):
    s = br.cmd("state", file="boarding.jpg", timeout=60)
    dls = [p for p in s.get("downloads", []) if os.path.exists(p)]
    pdf = next((p for p in dls if p.lower().endswith(".pdf")), None)
    pk = next((p for p in dls if p.lower().endswith(".pkpass")), None)
    if pdf:
        shutil.copy(pdf, os.path.join(out, "boarding.pdf"))
    else:
        r = br.cmd("pdf", timeout=60)
        if r.get("path") and os.path.exists(r["path"]):
            shutil.move(r["path"], os.path.join(out, "boarding.pdf"))
    if pk:
        shutil.copy(pk, os.path.join(out, "boarding.pkpass"))
    res = {k: _norm(str(a.get(k, "")))[:60] for k in ("summary", "seat", "seat_type", "flight", "origin", "destination", "date",
                                                       "boarding_time", "gate", "group", "passengers")}
    res["summary"] = _norm(str(a.get("summary", "")))[:240]
    job.update(status="done", result=res)
    checkin_step(job, "تم التشيك إن", "boarding.jpg")
    if job.get("booking"):
        path = _mem_file(job["uid"], "bookings")
        books = load(path, [])
        for b in books:
            if b.get("id") == job["booking"]:
                b["checkin"] = {"id": job["id"], "seat": res.get("seat", "")}
        save(path, books)
    seat = res.get("seat")
    send_push(job["uid"], "تم التشيك إن ✓", "%s%s" % (job["title"], (" · مقعدك %s" % seat) if seat else ""),
              {"open": "checkin", "checkin": job["id"]})


# ── حجز المطاعم والكافيهات: نفس المتصفح المخفي، يدوّر على طاولة فاضية ويحجز بعد ما تختار ──
# المرحلة 1: يدوّر (MyTable في السعودية، وOpenTable وTheFork وResy وSevenRooms وTableCheck برا، أو موقع المطعم)
#            ويرجع 3 أماكن بأوقاتها. المرحلة 2: تختار مكان ووقت، وهو يحجز.
# ما يدفع أبداً: عربون أو بطاقة ضمان ← يوقف ويعطيك الرابط تكمّل بنفسك.
DINE_PLATFORMS = """Where to look:
- Saudi Arabia: https://mytable.sa first (the main Saudi booking site), then the restaurant's own site.
- Abroad: OpenTable (US/UK/Canada/UAE), TheFork (Europe), Resy and SevenRooms (US, Dubai), TableCheck (Japan), Quandoo, or the restaurant's own site.
- To discover places you may use the search tool, then open the booking site."""

DINE_TOOLS = [t for t in CHECKIN_TOOLS if t["name"] not in ("finish", "fail", "goto")] + [
    {"name": "goto", "description": "Open a URL (booking platforms, restaurant sites).",
     "input_schema": {"type": "object", "properties": {"url": {"type": "string"}, "note": {"type": "string"}}, "required": ["url", "note"]}},
    {"name": "search", "description": "Web search (returns titles, urls, snippets). Use it to discover restaurants and their booking pages.",
     "input_schema": {"type": "object", "properties": {"query": {"type": "string"}}, "required": ["query"]}},
    {"name": "propose", "description": "Phase 1 result: up to 3 places that have free tables near the requested time. The user picks one.",
     "input_schema": {"type": "object", "properties": {
         "city": {"type": "string"}, "timezone": {"type": "string", "description": "IANA zone of the city, e.g. Asia/Riyadh, Europe/London"},
         "places": {"type": "array", "items": {"type": "object", "properties": {
             "name": {"type": "string"}, "area": {"type": "string"}, "cuisine": {"type": "string"}, "rating": {"type": "string"},
             "platform": {"type": "string"}, "url": {"type": "string"}, "times": {"type": "array", "items": {"type": "string"}},
             "seating": {"type": "array", "items": {"type": "string"}}, "note": {"type": "string"}},
             "required": ["name", "times"]}}}, "required": ["places"]}},
    {"name": "finish", "description": "Phase 2: the reservation is confirmed on the site.",
     "input_schema": {"type": "object", "properties": {
         "restaurant": {"type": "string"}, "address": {"type": "string"}, "city": {"type": "string"}, "date": {"type": "string", "description": "YYYY-MM-DD"},
         "time": {"type": "string", "description": "HH:MM 24h, local time of the restaurant"}, "timezone": {"type": "string"},
         "party": {"type": "integer"}, "seating": {"type": "string"}, "ref": {"type": "string"}, "platform": {"type": "string"},
         "phone": {"type": "string"}, "manage_url": {"type": "string"}, "summary": {"type": "string"}}, "required": ["restaurant", "date", "time"]}},
    {"name": "fail", "description": "Stop: nothing bookable online (closed, fully booked, phone/WhatsApp only). Give the phone or WhatsApp link if you found it.",
     "input_schema": {"type": "object", "properties": {"reason": {"type": "string"}, "phone": {"type": "string"}, "url": {"type": "string"}},
                      "required": ["reason"]}},
]

DINE_SYSTEM = """You operate a real web browser to book a restaurant or cafe table for the user.
User request (Saudi Arabic): «{request}»
Now: {now} ({tz}). Home city: {home}. If the request names no city, use the city of an upcoming trip on that date, else the home city.
Upcoming trips: {trips}
{platforms}

PHASE 1: find up to 3 suitable places with REAL free slots close to the requested time (check availability on the booking site; do not guess times).
Then call propose. Prefer places that match the cuisine/area/mood asked. Times as HH:MM (24h).
PHASE 2 starts when you receive the user's pick: open that place, choose that date/time/party/seating, fill the guest details with placeholders
{{{{first_name}}}} {{{{last_name}}}} {{{{phone}}}} {{{{email}}}}, add the note if any, confirm, then call finish with the details shown.
Rules:
- NEVER pay, never enter card details, never accept a deposit or card guarantee. If the site requires it, call fail with the reason and the url so the user can finish it.
- If a verification code is sent, call ask_otp then type {{{{otp}}}}. If you need a decision, call ask_user.
- Decline marketing opt-ins. Accept cookies.
- One tool per turn. Every "note" is a very short Saudi Arabic phrase. ask_user/fail texts in short Saudi Arabic. Place names as on the site."""


def dine_trips(uid):
    out = []
    for b in load(_mem_file(uid, "bookings"), []):
        if b.get("type") in ("flight", "hotel") and b.get("start", "") >= datetime.date.today().isoformat():
            out.append("%s %s %s" % (b.get("type"), b.get("start", "")[:10], b.get("city") or b.get("title", "")))
    return "; ".join(out[:6]) or "none"


def dine_busy(uid):
    """«بالوقت المناسب لي»: مواعيدك المشغولة الأسبوع هذا (من iCloud) عشان يختار وقت فاضي."""
    try:
        s = datetime.datetime.now().astimezone()
        evs = [e for e in ical_events(s, s + datetime.timedelta(days=7)) if not e.get("all_day")]
    except Exception:
        return ""
    if not evs:
        return ""
    return "\n(User's calendar this week, local time — they are busy then, prefer free times: " + "; ".join(
        "%s %s" % (str(e.get("start", ""))[:16].replace("T", " "), str(e.get("title", ""))[:30]) for e in evs[:15]) + ")"


def dine_start(uid, request, conversation=""):
    if not os.path.exists(BROWSER_PY):
        raise ValueError("المتصفح مو مركّب على الماك. شغّل: bash mac-setup/browser/install-browser.sh")
    u = find_user_by_id(uid) or {}
    key = u.get("claude_key") or shared_claude_key()
    if not key:
        raise ValueError("حجز المطاعم يحتاج مفتاح Claude في البوابة.")
    with CHECKIN_LOCK:
        if any(j["status"] in ("running", "need_otp", "need_input", "need_pick") for j in CHECKIN_JOBS.values()):
            raise ValueError("فيه شغل بالمتصفح الحين (تشيك إن أو حجز). استنى يخلص.")
    os.makedirs(CHECKIN_DIR, exist_ok=True)
    checkin_cleanup()
    jid = secrets.token_hex(5)
    os.makedirs(checkin_dir(jid), exist_ok=True)
    d = travel_load()
    me = d["passengers"][0] if d["passengers"] else {}
    v = {"first_name": (me.get("first") or "").title(), "last_name": (me.get("last") or "").title(),
         "phone": d["contact"].get("phone", ""), "email": d["contact"].get("email", "")}
    job = {"id": jid, "kind": "dine", "uid": uid, "airline": "", "airline_name": "", "pnr": "", "seat": "",
           "title": _norm(request)[:80], "request": _norm(request)[:400] + dine_busy(uid), "status": "running", "steps": [], "question": None,
           "options": None, "pick": None, "result": None, "error": None, "started": int(time.time()), "finished": None,
           "booking": None, "conversation": conversation, "event": threading.Event(), "answer": None, "vars": v, "key": key}
    with CHECKIN_LOCK:
        CHECKIN_JOBS[jid] = job
    checkin_save(job)
    threading.Thread(target=dine_run, args=(job,), daemon=True).start()
    return job


def dine_public(job):
    x = checkin_public(job)
    x.update({k: job.get(k) for k in ("kind", "request", "options", "pick", "fail_phone", "fail_url")})
    return x


def dine_run(job):
    out = checkin_dir(job["id"])
    br = None
    try:
        br = Browser(out)
        _dine_loop(job, br, out)
    except CheckinStop:
        job.update(status="stopped", error="وقّفته")
    except Exception as e:
        job.update(status="failed", error=str(e)[:300])
    finally:
        if br:
            br.close()
        job.update(finished=int(time.time()), question=None)
        job.pop("key", None)
        checkin_save(job)
        with CHECKIN_LOCK:
            CHECKIN_JOBS.pop(job["id"], None)


def _dine_loop(job, br, out):
    v = job["vars"]
    cfg = load(CONFIG, {})
    tz = cfg.get("timezone") or "Asia/Riyadh"
    system = DINE_SYSTEM.format(request=job["request"], now=datetime.datetime.now().strftime("%A %Y-%m-%d %H:%M"), tz=tz,
                                home=cfg.get("home_city") or "الرياض", trips=dine_trips(job["uid"]), platforms=DINE_PLATFORMS)
    model = cfg.get("checkin_model") or CHECKIN_MODEL
    checkin_step(job, "أدوّر على أماكن فيها طاولة")
    n = 0

    def state(note=None):
        nonlocal n
        n += 1
        s = br.cmd("state", file="step-%d.jpg" % n, timeout=60)
        if s.get("error"):
            return [{"type": "text", "text": "state error: " + s["error"]}]
        if note:
            checkin_step(job, note, "step-%d.jpg" % n)
        els = json.dumps(s.get("elements", []), ensure_ascii=False)
        for sec in (v.get("phone"), v.get("email")):
            if sec:
                els = els.replace(sec, "***")
        return [{"type": "image", "source": {"type": "base64", "media_type": "image/jpeg", "data": s["shot"]}},
                {"type": "text", "text": "URL: %s\nTitle: %s\nElements: %s" % (s.get("url"), s.get("title"), els[:14000])}]

    messages = [{"role": "user", "content": [{"type": "text", "text": "Start phase 1. The browser is on a blank page; use goto or search."}]}]
    deadline = time.time() + 30 * 60
    for _ in range(90):
        if job.get("stop"):
            raise CheckinStop()
        if time.time() > deadline:
            raise RuntimeError("طوّل أكثر من نص ساعة، وقفت.")
        resp = claude_messages(job["key"], {"model": model, "max_tokens": 1500, "system": system, "tools": DINE_TOOLS, "messages": messages})
        blocks = resp.get("content", [])
        messages.append({"role": "assistant", "content": blocks})
        uses = [b for b in blocks if b.get("type") == "tool_use"]
        if not uses:
            messages.append({"role": "user", "content": [{"type": "text", "text": "Use one of the tools."}]})
            continue
        results = []
        for i, b in enumerate(uses):
            name, a = b["name"], b.get("input") or {}
            last = i == len(uses) - 1
            note = a.get("note") or ""
            msg, want_state = "ok", True
            if name in ("click", "type", "select", "key", "scroll", "wait", "goto", "back"):
                if name == "goto":
                    url = str(a.get("url", ""))
                    r = br.cmd("goto", url=url) if url.startswith(("https://", "http://")) else {"error": "bad url"}
                elif name == "type":
                    r = br.cmd("type", id=a.get("id"), text=fill_vars(str(a.get("text", "")), v), enter=bool(a.get("enter")))
                elif name == "click":
                    r = br.cmd("click", id=a.get("id"), x=a.get("x", 0), y=a.get("y", 0))
                elif name == "select":
                    r = br.cmd("select", id=a.get("id"), option=str(a.get("option", "")))
                elif name == "key":
                    k = str(a.get("key", ""))
                    r = br.cmd("key", key=k) if k in ("Enter", "Tab", "Escape", "ArrowDown", "ArrowUp", "Backspace") else {"error": "key not allowed"}
                elif name == "scroll":
                    r = br.cmd("scroll", dy=int(a.get("dy", 600)))
                elif name == "wait":
                    r = br.cmd("wait", s=a.get("seconds", 2), timeout=20)
                else:
                    r = br.cmd("back")
                if r.get("error") == "blocked_pay":
                    msg, note = "BLOCKED: payment/deposit button. Never pay. Call fail with the url so the user can finish.", ""
                    checkin_step(job, "المطعم يطلب دفع، وقفت")
                elif r.get("error") == "blocked_card":
                    msg, note = "BLOCKED: card fields are never filled. Call fail with the url.", ""
                    checkin_step(job, "يطلب بطاقة، ما عبّيتها")
                elif r.get("error"):
                    msg = "error: " + r["error"]
            elif name == "search":
                res = searx_results(str(a.get("query", "")), n=8)
                checkin_step(job, "أبحث: %s" % _norm(str(a.get("query", "")))[:60])
                msg = json.dumps(res, ensure_ascii=False)[:6000] if res else "no results (search not configured). Go to the booking sites directly."
                want_state = False
            elif name == "ask_otp":
                checkin_step(job, "الموقع طلب رمز تحقق")
                v["otp"] = re.sub(r"\D", "", checkin_wait(job, "otp", a.get("prompt") or "الموقع أرسل رمز لجوالك"))[:10]
                checkin_step(job, "وصلني الرمز")
                msg = "The user gave the code. Type {{otp}} now."
            elif name == "ask_user":
                ans = checkin_wait(job, "choice", a.get("question", ""), a.get("options") or [])
                checkin_step(job, "اخترت: %s" % ans)
                msg = "User answered: " + ans
            elif name == "propose":
                msg = dine_wait_pick(job, a)
            elif name == "fail":
                job["fail_phone"] = _norm(str(a.get("phone", "")))[:30]
                job["fail_url"] = str(a.get("url", ""))[:300] if str(a.get("url", "")).startswith("https://") else ""
                raise RuntimeError(_norm(a.get("reason", "ما قدرت أحجز"))[:200])
            elif name == "finish":
                dine_finish(job, a)
                return
            if last and want_state:
                content = state(note or None)
                results.append({"type": "tool_result", "tool_use_id": b["id"], "content": [{"type": "text", "text": msg}] + content})
            else:
                results.append({"type": "tool_result", "tool_use_id": b["id"], "content": msg})
        messages.append({"role": "user", "content": results})
        _trim_images(messages)
    raise RuntimeError("خطوات كثيرة وما خلص. جرّب تحجز بنفسك.")


def dine_wait_pick(job, a):
    places = []
    for p in (a.get("places") or [])[:4]:
        if not isinstance(p, dict) or not p.get("name"):
            continue
        times = [t for t in (str(x)[:5] for x in (p.get("times") or [])) if re.match(r"^\d{1,2}:\d{2}$", t)][:6]
        if not times:
            continue
        places.append({k: _norm(str(p.get(k, "")))[:60] for k in ("name", "area", "cuisine", "rating", "platform", "note")}
                      | {"url": str(p.get("url", ""))[:300], "times": times, "seating": [str(s)[:20] for s in (p.get("seating") or [])][:4]})
    if not places:
        raise RuntimeError("ما لقيت مكان فيه طاولة فاضية قريب من الوقت اللي تبيه.")
    job.update(options={"city": _norm(str(a.get("city", "")))[:40], "timezone": str(a.get("timezone", ""))[:40], "places": places},
               status="need_pick", pick=None, answer=None)
    job["event"].clear()
    checkin_step(job, "لقيت مكان واحد" if len(places) == 1 else "لقيت %d أماكن، اختر" % len(places))
    checkin_save(job)
    job["event"].wait(CHECKIN_WAIT)
    if job.get("stop"):
        raise CheckinStop()
    pk = job.get("pick")
    if not pk:
        raise RuntimeError("ما اخترت مكان خلال ربع ساعة، وقفت.")
    job["status"] = "running"
    p = places[pk["place"]]
    checkin_step(job, "أحجز %s الساعة %s" % (p["name"], pk["time"]))
    checkin_save(job)
    return ("PHASE 2. The user picked «%s» (%s) at %s for %d people%s%s. Book it now on its site (%s)." % (
        p["name"], p.get("area", ""), pk["time"], pk["party"], (", seating: %s" % pk["seating"]) if pk.get("seating") else "",
        (", note for the restaurant: %s" % pk["note"]) if pk.get("note") else "", p.get("url") or p.get("platform") or "find it"))


def dine_finish(job, a):
    res = {k: _norm(str(a.get(k, "")))[:80] for k in ("restaurant", "address", "city", "date", "time", "timezone", "seating", "ref",
                                                       "platform", "phone", "summary")}
    res["party"] = int(a.get("party") or (job.get("pick") or {}).get("party") or 2)
    mu = str(a.get("manage_url", ""))
    res["manage_url"] = mu[:300] if mu.startswith("https://") else ""
    job.update(status="done", result=res)
    checkin_step(job, "انحجز")
    # للحجوزات: وقت المطعم بتوقيت الماك (لو برا السعودية)، عشان «اطلع الحين» والتذكير
    try:
        start = datetime.datetime.strptime("%s %s" % (res["date"], res["time"][:5]), "%Y-%m-%d %H:%M")
        if res.get("timezone"):
            from zoneinfo import ZoneInfo
            start = start.replace(tzinfo=ZoneInfo(res["timezone"])).astimezone().replace(tzinfo=None)
        res["start_local"] = start.strftime("%Y-%m-%dT%H:%M")
        path = _mem_file(job["uid"], "bookings")
        books = load(path, [])
        b = {"id": secrets.token_hex(4), "key": _key("book", "restaurant", res["restaurant"], start.strftime("%Y-%m-%dT%H:%M")),
             "type": "restaurant", "title": "حجز %s" % res["restaurant"], "start": start.strftime("%Y-%m-%dT%H:%M"), "end": "",
             "location": ", ".join(x for x in (res["restaurant"], res["address"], res["city"]) if x)[:160], "flight": "",
             "international": False, "created": int(time.time()), "city": res["city"][:40], "ref": res["ref"][:30],
             "details": "%d أشخاص%s" % (res["party"], (" · " + res["seating"]) if res["seating"] else ""), "dine": job["id"]}
        books.append(b)
        save(path, books[-40:])
        job["booking"] = b["id"]
        # في تقويم iCloud (لو مربوط)، عشان يطلع مع مواعيدك ويذكّرك
        try:
            ical_add({"title": b["title"], "start": b["start"], "location": b["location"],
                      "end": (start + datetime.timedelta(minutes=90)).strftime("%Y-%m-%dT%H:%M"),
                      "notes": "%s%s" % (b["details"], (" · رقم الحجز " + res["ref"]) if res["ref"] else "")})
        except Exception:
            pass
    except Exception as e:
        sys.stderr.write("dine booking: %s\n" % e)
    send_push(job["uid"], "انحجز ✓", "%s · %s %s · %d أشخاص" % (res["restaurant"], res["date"], res["time"], res["party"]),
              {"open": "bookings"})

def checkin_due(uid, u, b, st, now):
    """يُستدعى من booking_tick: أول ما يفتح التشيك إن يرسل إشعار، أو يبدأ لحاله لو مشغّل «بدون سؤال»."""
    al = airline_of(b.get("flight"))
    if not al or b.get("ci_notified") or b.get("checkin") or u.get("role") != "owner":
        return False
    if now < st - AIRLINES[al]["open_h"] * 3600 or st - now < 2 * 3600:
        return False
    b["ci_notified"] = int(now)
    d = travel_load()
    ref = re.sub(r"[^A-Z0-9]", "", str(b.get("ref", "")).upper())
    if d.get("auto") and PNR_RE.match(ref or "") and d["passengers"]:
        try:
            checkin_start(uid, al, ref, "", d.get("seat", "window"), [d["passengers"][0]["id"]], booking=b.get("id"), title=b.get("title", ""))
            send_push(uid, "بدأت التشيك إن", b.get("title", ""), {"open": "checkin"})
            return True
        except ValueError:
            pass
    send_push(uid, "فتح التشيك إن", "%s · أسويه؟" % b.get("title", ""), {"open": "checkin_prompt", "booking": b.get("id", "")})
    return True


def travel_flights(uid):
    out = []
    now = time.time()
    for b in load(_mem_file(uid, "bookings"), []):
        al = airline_of(b.get("flight"))
        st = booking_start(uid, b)
        if b.get("type") != "flight" or not al or not st or st < now:
            continue
        opens = st - AIRLINES[al]["open_h"] * 3600
        out.append({"id": b.get("id"), "title": b.get("title", ""), "start": b.get("start", ""), "start_ts": int(st),
                    "airline": al, "airline_name": AIRLINES[al]["name"], "ref": b.get("ref", ""), "opens_at": int(opens),
                    "open": opens <= now and st - now > 3600, "checkin": (b.get("checkin") or {}).get("id"),
                    "seat": (b.get("checkin") or {}).get("seat", "")})
    return sorted(out, key=lambda x: x["start_ts"])[:10]


# ── الحجوزات: تذكير الليلة اللي قبل، ووقت الطلعة (من البيت، مع الزحمة لو فيه مفتاح Google) ──
LEAVE_BUFFER = {"restaurant": 10, "appointment": 15, "event": 20, "train": 30, "car": 15, "taxi": 0}
BOOKING_TYPES = ("flight", "train", "hotel", "restaurant", "appointment", "event", "taxi", "car")
BOOKING_EMOJI = {"flight": "✈️", "train": "🚆", "hotel": "🏨", "restaurant": "🍽️", "taxi": "🚕", "car": "🚗"}


def booking_start(uid, b):
    """وقت البداية (للرحلة: من متابعة FlightAware لو موجودة، عشان التأخير)."""
    if b.get("flight_task"):
        u = find_user_by_id(uid)
        ft = next((x for x in (u or {}).get("tasks", []) if x["id"] == b["flight_task"]), None)
        st = (ft or {}).get("flight_state") or {}
        if st.get("cancelled"):
            return -1
        for k in ("est_out", "sched_out"):
            if st.get(k):
                ts = iso_ts(st[k])
                if ts:
                    return ts
    d = _parse_local(b.get("start", ""))
    return d.timestamp() if d else 0


def booking_buffer(b):
    if b.get("type") == "flight":
        return 180 if b.get("international") else 120
    return LEAVE_BUFFER.get(b.get("type"), 15)


def booking_dest(uid, b):
    if b.get("location"):
        return b["location"]
    if b.get("flight_task"):
        u = find_user_by_id(uid)
        ft = next((x for x in (u or {}).get("tasks", []) if x["id"] == b["flight_task"]), None)
        o = ((ft or {}).get("flight_state") or {}).get("origin") or {}
        if o.get("code") or o.get("city"):
            return "%s airport %s" % (o.get("city", ""), o.get("code", ""))
    return ""


GEO_CACHE = {}


def geocode(addr):
    if addr in GEO_CACHE:
        return GEO_CACHE[addr]
    key = load(CONFIG, {}).get("google_maps_key")
    res = None
    try:
        if key:
            j = _get_json("https://maps.googleapis.com/maps/api/geocode/json?" + urllib.parse.urlencode(
                {"address": addr, "key": key, "region": "sa", "language": "ar"}), timeout=10)
            loc = ((j.get("results") or [{}])[0].get("geometry") or {}).get("location")
            if loc:
                res = (loc["lat"], loc["lng"])
        if not res:
            r = urllib.request.urlopen(urllib.request.Request(
                "https://nominatim.openstreetmap.org/search?" + urllib.parse.urlencode({"q": addr, "format": "json", "limit": 1}),
                headers={"User-Agent": STUDIES_UA}), timeout=10)
            j = json.loads(r.read())
            if j:
                res = (float(j[0]["lat"]), float(j[0]["lon"]))
    except Exception:
        res = None
    GEO_CACHE[addr] = res
    return res


def eta_minutes(origin, dest):
    """دقايق السواقة من (lat, lng) للعنوان. يرجع (دقايق، المصدر) أو (None, سبب)."""
    key = load(CONFIG, {}).get("google_maps_key")
    if key:
        try:
            body = json.dumps({"origin": {"location": {"latLng": {"latitude": origin[0], "longitude": origin[1]}}},
                               "destination": {"address": dest}, "travelMode": "DRIVE",
                               "routingPreference": "TRAFFIC_AWARE", "languageCode": "ar"}).encode()
            r = urllib.request.urlopen(urllib.request.Request(
                "https://routes.googleapis.com/directions/v2:computeRoutes", data=body,
                headers={"Content-Type": "application/json", "X-Goog-Api-Key": key,
                         "X-Goog-FieldMask": "routes.duration,routes.distanceMeters"}), timeout=15)
            routes = json.loads(r.read()).get("routes") or []
            if routes:
                return int(round(int(str(routes[0]["duration"]).rstrip("s")) / 60)), "google"
        except Exception as e:
            sys.stderr.write("google routes: %s\n" % e)
    d = geocode(dest)
    if not d:
        return None, "ما لقيت المكان على الخريطة"
    la1, lo1, la2, lo2 = map(math.radians, (origin[0], origin[1], d[0], d[1]))
    km = 6371 * 2 * math.asin(math.sqrt(math.sin((la2 - la1) / 2) ** 2 + math.cos(la1) * math.cos(la2) * math.sin((lo2 - lo1) / 2) ** 2))
    return int(round(km * 1.35 / 50 * 60 + 10)), "approx"


def maps_url(dest):
    return "https://www.google.com/maps/dir/?api=1&" + urllib.parse.urlencode({"destination": dest, "travelmode": "driving"})


def booking_public(uid, b):
    st = booking_start(uid, b)
    return dict({k: v for k, v in b.items() if k not in ("key",)},
                start_ts=int(st) if st > 0 else 0, cancelled=st == -1, buffer=booking_buffer(b),
                map_url=maps_url(booking_dest(uid, b)) if booking_dest(uid, b) else "")


def booking_tick(uid, u):
    path = _mem_file(uid, "bookings")
    books = load(path, [])
    if not books:
        return
    now = time.time()
    changed = False
    home = u.get("home")
    for b in books:
        st = booking_start(uid, b)
        if st == -1 or (st and now > st + 3600):
            if not b.get("done"):
                b["done"] = int(now)
                changed = True
            continue
        if not st:
            continue
        if b.get("type") == "flight" and checkin_due(uid, u, b, st, now):
            changed = True
        when = datetime.datetime.fromtimestamp(st)
        # الليلة اللي قبل · 9 المسا
        eve = datetime.datetime.combine(when.date() - datetime.timedelta(days=1), datetime.time(21, 0)).timestamp()
        if not b.get("eve") and b.get("type") != "taxi" and now >= eve and st - now > 3 * 3600:
            b["eve"] = int(now)
            changed = True
            day = "بكرة" if when.date() == datetime.date.today() + datetime.timedelta(days=1) else when.strftime("%m-%d")
            extra = ""
            if b.get("type") == "flight" and b.get("flight_task"):
                ft = next((x for x in u.get("tasks", []) if x["id"] == b["flight_task"]), None)
                fs = (ft or {}).get("flight_state") or {}
                if fs.get("term_out"):
                    extra += " · صالة %s" % fs["term_out"]
                extra += (" · البوابة %s" % fs["gate_out"]) if fs.get("gate_out") else " · البوابة للحين ما تحددت"
            send_push(uid, b["title"], "%s %s%s%s" % (day, when.strftime("%H:%M"), (" · " + b["location"]) if b.get("location") and b.get("type") != "flight" else "", extra),
                      {"open": "bookings"})
        if b.get("type") == "taxi" and not b.get("leave") and now >= st - 600:
            b["leave"] = int(now)
            changed = True
            send_push(uid, b["title"], "التاكسي بعد %d دقايق%s" % (max(int((st - now) / 60), 0),
                      (" · " + b["location"]) if b.get("location") else ""), {"open": "bookings", "booking": b["id"]})
            continue
        if b.get("type") in ("hotel", "taxi") or b.get("leave"):
            continue
        buf = booking_buffer(b)
        arrive = st - buf * 60
        if now < arrive - 4 * 3600 or now < b.get("next_eta", 0):
            continue
        dest = booking_dest(uid, b)
        mins, src = (None, "")
        if home and dest:
            mins, src = eta_minutes((home["lat"], home["lng"]), dest)
        if mins is None:
            mins, src = 45, "guess"
        b["eta"] = {"minutes": mins, "source": src, "at": int(now)}
        leave = arrive - mins * 60 - 5 * 60
        b["leave_at"] = int(leave)
        b["next_eta"] = int(now + (900 if leave - now > 3600 else 300))
        changed = True
        if now >= leave - 60:
            b["leave"] = int(now)
            how = {"google": "مع الزحمة", "approx": "تقريباً", "guess": "تقدير (حدد موقع البيت عشان أحسبه)"}.get(src, "")
            send_push(uid, "اطلع الحين عشان ما تتأخر",
                      "%s · الطريق %d دقيقة %s · لازم توصل قبل %s بـ %d دقيقة" % (b["title"], mins, how, when.strftime("%H:%M"), buf),
                      {"open": "bookings", "booking": b["id"]})
    if changed:
        books = [b for b in books if not (b.get("done") and now - b["done"] > 2 * 86400)]
        save(path, books)


def booking_worker():
    while True:
        time.sleep(60)
        for u in load(USERS, {"users": []})["users"]:
            try:
                booking_tick(u["id"], u)
            except Exception as e:
                sys.stderr.write("bookings: %s\n" % e)


# ── برنامج الرحلة: الحجوزات المتتالية (فيها طيران أو قطار أو فندق) تنجمع في رحلة وحدة يوم بيوم ──
DAYS_FULL = ["الاثنين", "الثلاثاء", "الأربعاء", "الخميس", "الجمعة", "السبت", "الأحد"]
MONTHS_AR = ["يناير", "فبراير", "مارس", "أبريل", "مايو", "يونيو", "يوليو", "أغسطس", "سبتمبر", "أكتوبر", "نوفمبر", "ديسمبر"]


def _day_label(d):
    return "%s %d %s" % (DAYS_FULL[d.weekday()], d.day, MONTHS_AR[d.month - 1])


def _hm(d):
    h = d.hour % 12 or 12
    return "%d:%02d %s" % (h, d.minute, "ص" if d.hour < 12 else "م")


def build_trips(uid, books):
    """يرجع (رحلات، حجوزات برا الرحلات)."""
    rows = []
    for b in books:
        st = booking_start(uid, b)
        if st <= 0:
            continue
        end = _parse_local(b.get("end", ""))
        rows.append((st, max(st, end.timestamp()) if end else st, b))
    rows.sort(key=lambda r: r[0])
    groups, cur = [], []
    for r in rows:
        if cur and r[0] <= max(x[1] for x in cur) + 36 * 3600:
            cur.append(r)
        else:
            if cur:
                groups.append(cur)
            cur = [r]
    if cur:
        groups.append(cur)
    trips, single = [], []
    for g in groups:
        if not any(r[2].get("type") in ("flight", "train", "hotel") for r in g) or len(g) < 2:
            single += [r[2] for r in g]
            continue
        cities = [r[2].get("city") for r in g if r[2].get("city") and r[2].get("type") in ("hotel", "flight", "train")]
        home_city = next((r[2].get("city") for r in reversed(g) if r[2].get("type") == "flight"), None) if len(cities) > 1 else None
        dest = next((c for c in cities if c != home_city), None) or (cities[0] if cities else "")
        events = []
        for st, en, b in g:
            d = datetime.datetime.fromtimestamp(st)
            sub = " · ".join(x for x in (b.get("details"), ("رقم الحجز " + b["ref"]) if b.get("ref") else "") if x)
            if b.get("type") == "flight" and b.get("flight_task"):
                u = find_user_by_id(uid)
                ft = next((x for x in (u or {}).get("tasks", []) if x["id"] == b["flight_task"]), None)
                fs = (ft or {}).get("flight_state") or {}
                bits = []
                if fs.get("cancelled"):
                    bits.append("انلغت ❌")
                elif (fs.get("delay") or 0) >= 15:
                    bits.append("متأخرة %d دقيقة" % fs["delay"])
                elif fs:
                    bits.append("في وقتها")
                if fs.get("term_out"):
                    bits.append("صالة %s" % fs["term_out"])
                if fs.get("gate_out"):
                    bits.append("البوابة %s" % fs["gate_out"])
                sub = " · ".join(bits + ([sub] if sub else []))
            if b.get("leave_at") and b.get("type") not in ("hotel", "taxi"):
                ld = datetime.datetime.fromtimestamp(b["leave_at"])
                eta = b.get("eta") or {}
                events.append({"at": ld.strftime("%Y-%m-%dT%H:%M"), "type": "leave", "leave": True,
                               "title": "اطلع" + (" للمطار" if b.get("type") == "flight" else " للمحطة" if b.get("type") == "train" else ""),
                               "sub": ("الطريق %d دقيقة%s" % (eta["minutes"], " مع الزحمة" if eta.get("source") == "google" else "")) if eta.get("minutes") else "",
                               "location": booking_dest(uid, b)})
            title = b["title"]
            if b.get("type") == "hotel":
                title = "الدخول · " + b["title"]
            events.append({"at": d.strftime("%Y-%m-%dT%H:%M"), "type": b.get("type", "event"), "title": title, "sub": sub,
                           "location": b.get("location", ""), "booking": b["id"]})
            if b.get("type") in ("hotel", "car") and en > st:
                e = datetime.datetime.fromtimestamp(en)
                events.append({"at": e.strftime("%Y-%m-%dT%H:%M"), "type": "checkout",
                               "title": ("الخروج · " if b.get("type") == "hotel" else "تسليم السيارة · ") + b["title"],
                               "sub": "", "location": b.get("location", "")})
        events.sort(key=lambda e: e["at"])
        days, share = [], ["برنامج رحلة %s" % dest if dest else "برنامج الرحلة"]
        for e in events:
            d = datetime.datetime.strptime(e["at"], "%Y-%m-%dT%H:%M")
            e["time"] = _hm(d)
            label = _day_label(d)
            if not days or days[-1]["label"] != label:
                days.append({"date": d.strftime("%Y-%m-%d"), "label": label, "items": []})
                share.append("\n" + label)
            days[-1]["items"].append(e)
            share.append("• %s  %s%s" % (e["time"], e["title"], (" (%s)" % e["sub"]) if e.get("sub") else ""))
        a, z = datetime.datetime.fromtimestamp(g[0][0]), datetime.datetime.fromtimestamp(max(r[1] for r in g))
        trips.append({"id": g[0][2]["id"], "title": ("رحلة " + dest) if dest else "رحلة",
                      "dates": "%s – %s" % (_day_label(a), _day_label(z)) if a.date() != z.date() else _day_label(a),
                      "count": len(g), "days": days, "share": "\n".join(share)})
    return trips, single


# ── تتبع الشحنات من شركة الشحن نفسها (17TRACK): ياخذ رقم التتبع من الإيميل ويسأل كل نص ساعة ──
T17 = "https://api.17track.net/track/v2.2/"
T17_STATUS = {"InfoReceived": "انشحنت", "InTransit": "في الطريق", "AvailableForPickup": "جاهزة للاستلام",
              "OutForDelivery": "خرجت للتوصيل", "DeliveryFailure": "ما قدروا يوصلونها", "Delivered": "وصلت",
              "Exception": "فيها مشكلة", "Expired": "انتهى التتبع", "NotFound": "للحين ما ظهرت عند شركة الشحن"}


def t17_call(op, numbers):
    key = load(CONFIG, {}).get("track17_key")
    if not key or not numbers:
        return {}
    req = urllib.request.Request(T17 + op, data=json.dumps([{"number": n} for n in numbers]).encode(), method="POST",
                                 headers={"17token": key, "Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=30) as r:
        return json.loads(r.read())


# ── حصة 17TRACK: الخطة المجانية 200 رقم للأبد. نوفّرها ونحسبها ──
T17_FILE = os.path.join(HOME, "track17.json")
T17_MAX_AGE = 21 * 86400   # ما نسجّل شحنة أقدم من ٣ أسابيع
_t17_lock = threading.Lock()


def t17_plausible(num, manual=False):
    """رقم شكله رقم تتبع فعلاً (مو رقم طلب أو فاتورة)."""
    n = (num or "").strip().upper()
    if not re.fullmatch(r"[A-Z0-9\-]{8,40}", n):
        return False
    digits = sum(c.isdigit() for c in n)
    if manual:
        return digits >= 5
    # أرقام الطلبات فيها شرطات غالباً (مثل طلب أمازون 112-1234567-1234567)، وأرقام التتبع لا
    if "-" in n or len(set(n)) < 4 or digits < 8:
        return False
    # أشكال معروفة: UPS، البريد الدولي (XX123456789CN)، أمازون، أو أرقام طويلة (أرامكس، DHL، سمسا…)
    return bool(re.fullmatch(r"1Z[A-Z0-9]{16}", n) or re.fullmatch(r"[A-Z]{2}\d{9}[A-Z]{2}", n)
                or re.fullmatch(r"TBA\d{9,15}", n) or re.fullmatch(r"\d{10,30}", n)
                or (len(n) >= 10 and digits >= len(n) * 0.6))


def t17_quota(refresh=False):
    """الحصة: من 17TRACK نفسها (getquota)، ونحفظها عشان التطبيق يعرضها."""
    st = load(T17_FILE, {})
    if refresh or time.time() - st.get("at", 0) > 6 * 3600:
        try:
            d = (t17_call_raw("getquota", {}).get("data") or {})
            if "quota_remain" in d:
                st.update(total=d.get("quota_total"), used=d.get("quota_used"), remain=d.get("quota_remain"), at=int(time.time()))
                if (d.get("quota_remain") or 0) > 0:
                    st["exhausted"] = False
                save(T17_FILE, st)
        except Exception as e:
            sys.stderr.write("17track quota: %s\n" % e)
    return st


def t17_call_raw(op, body):
    key = load(CONFIG, {}).get("track17_key")
    if not key:
        return {}
    req = urllib.request.Request(T17 + op, data=json.dumps(body).encode(), method="POST",
                                 headers={"17token": key, "Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=30) as r:
        return json.loads(r.read())


def t17_exhausted(uid):
    """خلصت الحصة: نرجع للإيميل، وننبهك مرة وحدة بس."""
    st = load(T17_FILE, {})
    first = not st.get("exhausted")
    st.update(exhausted=True, remain=0, at=int(time.time()))
    save(T17_FILE, st)
    if first:
        send_push(uid, "17TRACK", "خلصت الحصة المجانية (200 رقم). الشحنات الجديدة بتتابعها من الإيميل مثل قبل.", {"open": "bookings"})


def t17_tick(uid):
    path = _mem_file(uid, "shipments")
    ships = load(path, [])
    todo = [x for x in ships if x.get("tracking") and len(x["tracking"]) >= 6 and not x.get("delivered")]
    if not todo:
        return
    changed, news = False, []
    now = int(time.time())
    # نسجّل بس: رقم شكله رقم تتبع، وشحنة جديدة (أو رقم لصقته بنفسك)، وما خلصت الحصة
    new = [x for x in todo if not x.get("t17") and not x.get("t17_skip")
           and t17_plausible(x["tracking"], x.get("manual"))
           and (x.get("manual") or now - (x.get("created") or now) <= T17_MAX_AGE)]
    if new and load(T17_FILE, {}).get("exhausted"):
        new = []
    if new:
        with _t17_lock:
            try:
                out = t17_call("register", [x["tracking"] for x in new])
                data = out.get("data") or {}
                ok = {a.get("number") for a in data.get("accepted", [])}
                for a in data.get("rejected", []):
                    err = a.get("error") or {}
                    msg = str(err.get("message", "")).lower()
                    if err.get("code") == -18019901:          # «مسجّل من قبل» يعتبر نجاح
                        ok.add(a.get("number"))
                    elif "quota" in msg or "insufficient" in msg or "limit" in msg:
                        t17_exhausted(uid)
                    else:                                        # رقم ما تعرفه 17TRACK: ما نعيد نحاول عليه
                        for x in new:
                            if x["tracking"] == a.get("number"):
                                x["t17_skip"] = now
                                changed = True
                for x in new:
                    if x["tracking"] in ok:
                        x["t17"] = now
                        changed = True
                if ok:
                    st = load(T17_FILE, {})
                    st["local_used"] = st.get("local_used", 0) + len(ok)
                    save(T17_FILE, st)
                    t17_quota(refresh=True)
            except Exception as e:
                sys.stderr.write("17track register: %s\n" % e)
    reg = [x for x in todo if x.get("t17")]
    if reg:
        try:
            out = t17_call("gettrackinfo", [x["tracking"] for x in reg])
        except Exception as e:
            sys.stderr.write("17track: %s\n" % e)
            out = {}
        info = {a.get("number"): a.get("track_info") or {} for a in (out.get("data") or {}).get("accepted", [])}
        for x in reg:
            ti = info.get(x["tracking"])
            if not ti:
                continue
            code = (ti.get("latest_status") or {}).get("status") or ""
            ev = ti.get("latest_event") or {}
            status = T17_STATUS.get(code, x.get("status", ""))
            where = (ev.get("location") or "").strip()
            eta = ((((ti.get("time_metrics") or {}).get("estimated_delivery_date") or {}).get("from")) or "")[:10]
            if status != x.get("status") or (ev.get("description") and ev.get("description") != x.get("event")):
                if status != x.get("status") and code not in ("NotFound",):
                    news.append("📦 شحنة %s: %s%s" % (x.get("vendor", ""), status, (" · " + where) if where else ""))
                x.update(status=status, event=(ev.get("description") or "")[:120], where=where[:60], updated=int(time.time()),
                         source="17track")
                if eta:
                    x["eta"] = eta
                if code == "Delivered":
                    x.setdefault("delivered", int(time.time()))
                changed = True
    if changed:
        save(path, ships)
    if news:
        send_push(uid, "الشحنات", " · ".join(news)[:180], {"open": "bookings"})


def _t17_public():
    """للتطبيق: كم باقي. ما ننتظر 17TRACK هنا، نحدّث بالخلفية لو قديم."""
    st = load(T17_FILE, {})
    if time.time() - st.get("at", 0) > 6 * 3600:
        threading.Thread(target=t17_quota, kwargs={"refresh": True}, daemon=True).start()
    remain = st.get("remain")
    if remain is None and st.get("local_used"):
        remain = max(0, 200 - st["local_used"])   # تقريبي لين توصل الحصة من 17TRACK
    if remain is None and not st.get("exhausted"):
        return None
    return {"remain": 0 if st.get("exhausted") else remain, "total": st.get("total") or 200,
            "exhausted": bool(st.get("exhausted"))}


def t17_worker():
    while True:
        time.sleep(1800)
        if not load(CONFIG, {}).get("track17_key") or not 7 <= datetime.datetime.now().hour < 23:
            continue
        for u in load(USERS, {"users": []})["users"]:
            try:
                t17_tick(u["id"])
            except Exception as e:
                sys.stderr.write("17track: %s\n" % e)


# ── الشحنات والحجوزات: فحص سريع كل ساعتين (بصمت، ينبهك بس لو فيه جديد) ──
def email_quick(uid, t):
    path = _mem_file(uid, "email-quick")
    last = load(path, {}).get("at") or int(time.time() - 3 * 3600)
    try:
        emails = mail_fetch(max(time.time() - last, 3600) + 600)
    except Exception as e:
        sys.stderr.write("email quick: %s\n" % e)
        return
    save(path, {"at": int(time.time())})
    u = find_user_by_id(uid)
    model = pick_local_model(t.get("model") or u.get("last_model", ""))
    if not emails or not model:
        return
    try:
        _, _, news = email_extras(uid, dict(t, bills=False), emails, model)
    except Exception as e:
        sys.stderr.write("email quick: %s\n" % e)
        return
    if news:
        send_push(uid, "الشحنات والحجوزات", " · ".join(news)[:180], {"open": "bookings"})


def email_quick_worker():
    while True:
        time.sleep(600)
        for u in load(USERS, {"users": []})["users"]:
            if u.get("role") != "owner":
                continue
            t = next((x for x in u.get("tasks", []) if x.get("kind") == "email" and x.get("enabled")), None)
            if not t or not (t.get("shipments") or t.get("bookings")) or t.get("running_since"):
                continue
            # شحنة للحين ما وصلت: نشيك كل ٣٠ دقيقة (عشان «خرجت للتوصيل» تطلع بوقتها)، وإلا كل ساعتين
            active = any(not x.get("delivered") and time.time() - x.get("updated", 0) < 10 * 86400
                         for x in load(_mem_file(u["id"], "shipments"), []))
            if time.time() - (load(_mem_file(u["id"], "email-quick"), {}).get("at") or 0) < (1800 if active else 2 * 3600):
                continue
            h = datetime.datetime.now().hour
            if h < 7 or h >= 23:   # بالليل ننام
                continue
            try:
                email_quick(u["id"], t)
            except Exception as e:
                sys.stderr.write("email quick: %s\n" % e)


# ══ الحالة الحية: Live Activity في الآيفون (شاشة القفل والـ Dynamic Island)، وإشعار ثابت في الأندرويد ══
LIVE_SENT = {}   # (uid, live id) → آخر حالة انرسلت
LIVE_FILE = os.path.join(HOME, "live-sent.json")


def _live_save():
    # نحفظها عشان لو انعادت البوابة ما تبدأ نفس الحالة مرة ثانية
    try:
        save(LIVE_FILE, {"%s|%s" % k: v for k, v in LIVE_SENT.items()})
    except Exception:
        pass


def _live_load():
    for k, v in (load(LIVE_FILE, {}) or {}).items():
        a, _, b = k.partition("|")
        LIVE_SENT.setdefault((a, b), v)


def _ts(v):
    t = iso_ts(v) if v else 0
    return int(t) if t else 0


def _phase_text(fs, now, dep, arr):
    if fs.get("cancelled"):
        return "انلغت", "bad"
    if fs.get("diverted"):
        return "تحوّلت لمطار ثاني", "bad"
    if fs.get("act_in"):
        return "وصلت", "ok"
    if fs.get("act_out"):
        return "في الجو", "ok"
    d = fs.get("delay") or 0
    if d >= 15:
        return "متأخرة %d دقيقة" % d, "warn"
    if dep and dep - now <= 45 * 60:
        return "الصعود", "warn"
    return "في وقتها", "ok"


def live_items(u):
    """الأشياء اللي تستاهل حالة حية الحين: رحلات، قطارات، تاكسي، شحنات خرجت للتوصيل."""
    now = time.time()
    uid = u["id"]
    out = []
    tasks = {t["id"]: t for t in u.get("tasks", [])}
    books = [b for b in load(_mem_file(uid, "bookings"), []) if not b.get("done")]
    used_flights = set()
    # الطيران: من حجز أو من مهمة متابعة رحلة
    flights = [(b, tasks.get(b.get("flight_task"))) for b in books if b.get("type") == "flight"]
    flights += [(None, t) for t in tasks.values() if t.get("kind") == "flight" and t.get("enabled")
                and not any(b.get("flight_task") == t["id"] for b in books)]
    for b, ft in flights:
        fs = (ft or {}).get("flight_state") or {}
        dep = _ts(fs.get("act_out") or fs.get("est_out") or fs.get("sched_out")) or (int(booking_start(uid, b)) if b else 0)
        arr = _ts(fs.get("act_in") or fs.get("est_in") or fs.get("sched_in"))
        if not dep or dep <= 0:
            continue
        end = (arr or dep + 4 * 3600) + 45 * 60
        if not (dep - 4 * 3600 <= now <= end) or fs.get("cancelled") and now > dep:
            continue
        fid = (b or {}).get("id") or ft["id"]
        used_flights.add(fid)
        status, tone = _phase_text(fs, now, dep, arr)
        o, d = fs.get("origin") or {}, fs.get("dest") or {}
        if fs.get("act_in"):
            line1 = " · ".join(x for x in (("البوابة %s" % fs["gate_in"]) if fs.get("gate_in") else "",
                                            ("العفش على السير %s" % fs["baggage"]) if fs.get("baggage") else "") if x)
        else:
            line1 = " · ".join(x for x in (("صالة %s" % fs["term_out"]) if fs.get("term_out") else "",
                                            ("البوابة %s" % fs["gate_out"]) if fs.get("gate_out") else "البوابة ما تحددت") if x)
        line2 = ""
        if b and b.get("leave_at") and not b.get("leave") and now < b["leave_at"] + 600:
            line2 = "اطلع للمطار %s" % _hm(datetime.datetime.fromtimestamp(b["leave_at"]))
        flight = (ft or {}).get("flight") or (b or {}).get("flight") or ""
        out.append({"id": "f-" + fid, "kind": "flight", "icon": "airplane",
                    "title": flight or (b or {}).get("title", "رحلة"), "subtitle": (b or {}).get("title", "") if flight else "",
                    "left": o.get("code") or "", "right": d.get("code") or "", "leftSub": _hm(datetime.datetime.fromtimestamp(dep)),
                    "rightSub": _hm(datetime.datetime.fromtimestamp(arr)) if arr else "",
                    "dep": dep, "arr": arr or 0, "status": status, "tone": tone, "line1": line1, "line2": line2,
                    "leaveAt": int(b["leave_at"]) if b and b.get("leave_at") else 0, "end": int(end),
                    "airline": (re.match(r"\s*([A-Za-z]{2}|[A-Za-z]\d|\d[A-Za-z])", flight) or [None, ""])[1].upper() if flight else ""})
    for b in books:
        st = booking_start(uid, b)
        if st <= 0:
            continue
        if b.get("type") == "train":
            en = _parse_local(b.get("end", ""))
            arr = int(en.timestamp()) if en else 0
            end = (arr or st + 2 * 3600) + 15 * 60
            if not (st - 3 * 3600 <= now <= end):
                continue
            line2 = ("اطلع للمحطة %s" % _hm(datetime.datetime.fromtimestamp(b["leave_at"]))) if b.get("leave_at") and now < b["leave_at"] + 600 else ""
            out.append({"id": "t-" + b["id"], "kind": "train", "icon": "tram.fill", "title": b["title"], "subtitle": b.get("location", ""),
                        "left": "", "right": b.get("city", ""), "leftSub": _hm(datetime.datetime.fromtimestamp(st)),
                        "rightSub": _hm(en) if en else "", "dep": int(st), "arr": arr,
                        "status": "انطلق" if now >= st else "في وقته", "tone": "ok", "line1": b.get("details", ""), "line2": line2,
                        "leaveAt": int(b.get("leave_at") or 0), "end": int(end)})
        elif b.get("type") == "taxi":
            if not (st - 30 * 60 <= now <= st + 10 * 60):
                continue
            out.append({"id": "x-" + b["id"], "kind": "taxi", "icon": "car.fill", "title": b["title"], "subtitle": b.get("location", ""),
                        "left": "", "right": "", "leftSub": "", "rightSub": "", "dep": int(st), "arr": 0,
                        "status": "وصل وقته" if now >= st else "قرّب", "tone": "warn" if now >= st - 600 else "ok",
                        "line1": b.get("details", ""), "line2": "", "leaveAt": 0, "end": int(st + 10 * 60)})
    for s in load(_mem_file(uid, "shipments"), []):
        st = s.get("status", "")
        if ship_status(st) == "خرجت للتوصيل" and not s.get("delivered") and now - s.get("updated", 0) < 12 * 3600:
            out.append({"id": "s-" + s["key"], "kind": "shipment", "icon": "shippingbox.fill",
                        "title": "شحنة %s" % s.get("vendor", ""), "subtitle": s.get("carrier", ""),
                        "left": "", "right": "", "leftSub": "", "rightSub": "", "dep": 0, "arr": 0,
                        "status": "خرجت للتوصيل", "tone": "ok", "line1": s.get("tracking", ""),
                        "line2": "المندوب في الطريق", "step": 2,
                        "leaveAt": 0, "end": int(s.get("updated", now) + 12 * 3600)})
    return out


def _live_apns(u, token, payload):
    apns = load(CONFIG, {}).get("apns")
    if not apns:
        return False
    host = "api.sandbox.push.apple.com" if token.get("env") == "sandbox" else "api.push.apple.com"
    try:
        r = subprocess.run(
            ["curl", "-sS", "--http2", "-m", "20", "-w", "\n%{http_code}",
             "-H", "authorization: bearer " + apns_jwt(apns),
             "-H", "apns-topic: " + apns.get("topic", "com.imosaab.mosaadi") + ".push-type.liveactivity",
             "-H", "apns-push-type: liveactivity", "-H", "apns-priority: 10",
             "--data-binary", "@-", "https://%s/3/device/%s" % (host, token["token"])],
            input=json.dumps(payload, ensure_ascii=False).encode(), capture_output=True, timeout=30)
        out = r.stdout.decode(errors="replace").rsplit("\n", 1)
        if out[-1].strip() != "200":
            sys.stderr.write("live push %s: %s\n" % (out[-1].strip(), out[0][:200]))
            return False
        return True
    except Exception as e:
        sys.stderr.write("live push: %s\n" % e)
        return False


def live_send(u, item, event):
    """event: start / update / end. الآيفون: Live Activity. الأندرويد: إشعار ثابت."""
    uid = u["id"]
    state = {k: item[k] for k in ("title", "subtitle", "left", "right", "leftSub", "rightSub", "dep", "arr",
                                    "status", "tone", "line1", "line2", "leaveAt", "icon")}
    # الشكل الجديد: شعار الشركة ومرحلة الشحنة (التطبيقات القديمة تتجاهلها)
    for k in ("airline", "step"):
        if item.get(k) not in (None, ""):
            state[k] = item[k]
    now = int(time.time())
    if u.get("up"):
        send_unifiedpush(u, item["title"], item["status"], {"live": dict(state, id=item["id"], kind=item["kind"], event=event)})
        LIVE_UP_AT[(uid, item["id"])] = now
    if event == "refresh":
        return   # تذكير للأندرويد بس: الآيفون يحتفظ بالحالة لحاله
    tokens = u.get("live_tokens", {})
    aps = {"timestamp": now, "event": event, "content-state": state}
    if event == "end":
        aps["dismissal-date"] = now + 15 * 60
    if event == "start":
        aps.update({"attributes-type": "MosaadiLiveAttributes", "attributes": {"liveID": item["id"], "kind": item["kind"]},
                    "alert": {"title": item["title"], "body": item["status"]}})
        for t in u.get("live_start", []):
            _live_apns(u, t, {"aps": aps})
    elif tokens.get(item["id"]):
        _live_apns(u, tokens[item["id"]], {"aps": aps})


LIVE_UP_AT = {}   # (user, live id) → آخر مرة أرسلنا الحالة للأندرويد


def live_tick(u):
    if u.get("live_off"):
        return
    uid = u["id"]
    items = {i["id"]: i for i in live_items(u)}
    sent = {k[1]: v for k, v in LIVE_SENT.items() if k[0] == uid}
    for lid, it in items.items():
        key = json.dumps({k: v for k, v in it.items() if k != "end"}, sort_keys=True, ensure_ascii=False)
        if lid not in sent:
            live_send(u, it, "start")
            LIVE_SENT[(uid, lid)] = key
        elif sent[lid] != key:
            live_send(u, it, "update")
            LIVE_SENT[(uid, lid)] = key
        elif u.get("up") and time.time() - LIVE_UP_AT.get((uid, lid), 0) > 30 * 60:
            # الأندرويد: لو فاته إشعار (الجوال طافي، أو الإشعار انشال) يرجع يطلع، بدون صوت
            live_send(u, it, "refresh")
    for lid in set(sent) - set(items):
        last = json.loads(sent[lid])
        live_send(u, dict(last, id=lid), "end")
        LIVE_SENT.pop((uid, lid), None)
    if {k[1]: v for k, v in LIVE_SENT.items() if k[0] == uid} != sent:
        _live_save()
    if any(k not in items for k in u.get("live_tokens", {})):
        update_user(uid, lambda x: x.update(live_tokens={k: v for k, v in x.get("live_tokens", {}).items() if k in items}))


def live_worker():
    _live_load()
    while True:
        time.sleep(60)
        for u in load(USERS, {"users": []})["users"]:
            try:
                live_tick(u)
            except Exception as e:
                sys.stderr.write("live: %s\n" % e)


# ── شاشة الأتمتة في التطبيق ──
def auto_set(uid, key, enabled, req=None):
    req = req or {}
    d = next((x for x in AUTO_DEFS if x[0] == key), None)
    if not d:
        return False

    def put(x):
        ts = x.setdefault("tasks", [])
        if key in EMAIL_FLAGS:
            et = next((t for t in ts if t.get("kind") == "email"), None)
            if et is None:
                if not enabled or len(ts) >= TASKS_MAX:
                    return
                et = clean_task({"kind": "email", "repeat": "daily", "time": "09:00"})
                ts.insert(0, et)
            et[key] = bool(enabled)
            if enabled and not et.get("enabled"):
                et["enabled"] = True
                et["next_run"] = int(task_next_run(et))
            return
        t = next((t for t in ts if t.get("kind") == key), None)
        raw = dict(d[3], kind=key, title=d[1], enabled=bool(enabled))
        for k in ("time", "days", "repeat", "backups"):
            if k in req:
                raw[k] = req[k]
        if t is None:
            if len(ts) >= TASKS_MAX:
                return
            ts.insert(0, clean_task(raw))
        else:
            raw = {k: v for k, v in raw.items() if k in ("enabled", "kind") or k in req}
            ts[ts.index(t)] = clean_task(raw, t)
    update_user(uid, put)
    return True


def auto_listing(u):
    owner = u.get("role") == "owner"
    ts = u.get("tasks", [])
    et = next((t for t in ts if t.get("kind") == "email"), None)
    items = []
    for key, title, owner_only, defaults in AUTO_DEFS:
        if owner_only and not owner:
            continue
        if key in EMAIL_FLAGS:
            on = bool(et and et.get("enabled") and et.get(key))
            items.append({"key": key, "title": title, "enabled": on, "task": et["id"] if et else "",
                          "schedule": ("مع ملخص الإيميل · " + et.get("schedule", "")) if et else "مع ملخص الإيميل"})
            continue
        t = next((t for t in ts if t.get("kind") == key), None)
        sched = "على طول · قراءة بس" if key == "watch" else (t or {}).get("schedule") or describe_schedule(dict(defaults or {}))
        if key == "backup" and t:
            names = {x["id"]: x["name"] for x in load(CONFIG, {}).get("servers", [])}
            got = [names[b["server"]] for b in t.get("backups") or [] if b.get("server") in names]
            sched += " · " + ("، ".join(dict.fromkeys(got)) if got else "أضف سيرفر")
        if key == "readlater":
            sched += " · %d محفوظة" % len(load(_mem_file(u["id"], "readlater"), []))
        items.append({"key": key, "title": title, "enabled": bool(t and t.get("enabled")), "task": t["id"] if t else "",
                      "schedule": sched})
    raw_books = [b for b in load(_mem_file(u["id"], "bookings"), []) if not b.get("done")]
    trips, single = build_trips(u["id"], raw_books)
    in_trips = {e.get("booking") for tr in trips for d in tr["days"] for e in d["items"] if e.get("booking")}
    trip_books = [booking_public(u["id"], b) for b in raw_books if b["id"] in in_trips]
    books = [booking_public(u["id"], b) for b in single]
    books.sort(key=lambda b: b.get("start_ts") or 0)
    ships = ships_public(load(_mem_file(u["id"], "shipments"), []))
    cfg = load(CONFIG, {})
    return {"live": not u.get("live_off"), "items": items, "trips": trips, "trip_bookings": trip_books, "bookings": books, "shipments": ships, "home": bool(u.get("home")),
            "maps": bool(cfg.get("google_maps_key")), "tracking": bool(cfg.get("track17_key")),
            "tracking_quota": _t17_public() if cfg.get("track17_key") else None,
            "servers": [{"id": s["id"], "name": s["name"]} for s in cfg.get("servers", [])] if owner else []}


def _run_task_safe(uid, t):
    try:
        run_task(uid, t)
    except Exception as e:
        sys.stderr.write("task failed: %s\n" % e)


# ── التعلّم بالخلفية ──
BUSY = {"active": 0, "last": 0.0}
BUSY_LOCK = threading.Lock()
LEARN_QUEUE = []
LEARN_EVENT = threading.Event()
LEARN_IDLE = 45   # ثواني بدون أسئلة قبل ما يبدأ


def learn_worker():
    while True:
        LEARN_EVENT.wait()
        while True:
            with BUSY_LOCK:
                idle = BUSY["active"] == 0 and time.time() - BUSY["last"] > LEARN_IDLE
                job = LEARN_QUEUE.pop(0) if idle and LEARN_QUEUE else None
                if not LEARN_QUEUE and job is None and idle:
                    LEARN_EVENT.clear()
                    break
            if job is None:
                time.sleep(5)
                continue
            try:
                learn_now(job)
            except Exception as e:
                sys.stderr.write("learn failed: %s\n" % e)


def learn_now(job):
    u = find_user_by_id(job["user"])
    if not u:
        return
    prompt = LEARN_PROMPT_V2.replace("{memory}", _mem_list(mem_items(u))).replace("{convo}", job["convo"])
    out = ask_json(job["model"], prompt)

    def do(x):
        items = mem_items(x)
        changes = apply_changes(items, out, job.get("conversation", ""), job.get("title", ""), strict=True)
        x["last_model"] = job["model"]
        if changes:
            set_mem(x, items)
            x["learned"] = {"lines": [c["new"] for c in changes if c.get("new")], "changes": changes,
                            "at": int(time.time())}
    update_user(job["user"], do)
    EMBED_EVENT.set()


def gateway_id():
    """رقم ثابت للبوابة: الجوال يتأكد منه قبل ما يرسل المفتاح لعنوان البيت (http)، عشان سيرفر ثاني بنفس العنوان في شبكة غريبة ما ياخذه."""
    cfg = load(CONFIG, {})
    if not cfg.get("gid"):
        with LOCK:
            cfg = load(CONFIG, {})
            if not cfg.get("gid"):
                cfg["gid"] = secrets.token_hex(8)
                save(CONFIG, cfg)
    return cfg["gid"]


def shared_settings(u):
    """الإعدادات اللي ياخذها أي جهاز بعد الربط."""
    cfg = load(CONFIG, {})
    shared = cfg.get("shared", {})
    out = {}
    if has(u, "servers") and shared.get("kuma_slug"):
        out["kuma_slug"] = shared["kuma_slug"]
    if shared.get("wake_url") and cfg.get("wake_token"):
        out["wake_url"] = shared["wake_url"]
        out["wake_token"] = cfg["wake_token"]
    out["flights"] = bool(cfg.get("aeroapi_key"))   # متابعة الرحلات جاهزة؟
    out["maps"] = bool(cfg.get("google_maps_key"))
    out["tracking"] = bool(cfg.get("track17_key"))
    return out


def mac_address():
    """عنوان كرت الشبكة (للتصحية). السلك أول، وبعده الواي فاي."""
    for dev in ("en0", "en1"):
        try:
            out = subprocess.run(["ifconfig", dev], capture_output=True, text=True, timeout=5).stdout
        except Exception:
            continue
        m = re.search(r"ether ([0-9a-f:]{17})", out)
        if m and "status: active" in out:
            return dev, m.group(1)
    return None, None


WAKER = r'''import os, socket, http.server
MAC = bytes.fromhex(os.environ["MAC"].replace(":", "").replace("-", ""))
PACKET = b"\xff" * 6 + MAC * 16
TOKEN = os.environ["TOKEN"]
class H(http.server.BaseHTTPRequestHandler):
    def do_POST(self):
        if self.path.rstrip("/") != "/wake" or self.headers.get("Authorization") != "Bearer " + TOKEN:
            self.send_response(403); self.end_headers(); return
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
        for addr in ("255.255.255.255", os.environ.get("BROADCAST", "")):
            for port in (9, 7):
                if addr: s.sendto(PACKET, (addr, port))
        self.send_response(200); self.send_header("Content-Type", "application/json"); self.end_headers()
        self.wfile.write(b'{"ok": true}')
    def do_GET(self):
        self.send_response(200); self.end_headers(); self.wfile.write(b'{"waker": true}')
http.server.ThreadingHTTPServer(("", int(os.environ.get("PORT", "9009"))), H).serve_forever()
'''


def find_user_by_id(user_id):
    return next((x for x in load(USERS, {"users": []})["users"] if x["id"] == user_id), None)


def services(u=None):
    """الخدمات اللي في البوابة، ولو فيه مستخدم: اللي مسموحة له بس."""
    names = [k for k, v in load(CONFIG, {}).get("upstreams", {}).items() if v]
    if (u is not None and u.get("claude_key")) or shared_claude_key():
        names.append("claude")
    if u is not None:
        names = [n for n in names if n in SERVICE_PERM and has(u, SERVICE_PERM[n])]
    return sorted(set(names))


# ── تصدير الردود كملفات: Word وExcel وPowerPoint (على الماك، بدون مكتبات) ──
# PDF ينسوى في الجوال نفسه. الرسوم البيانية: صورة في Word وPowerPoint (عن طريق qlmanage)، ورسم أصلي في Excel.
from xml.sax.saxutils import escape as _xe

_AR = re.compile(r"[؀-ۿ]")


def md_blocks(md):
    """Markdown → قطع: h / p / li / table / chart / code / rule."""
    out, para = [], []

    def flush():
        t = "\n".join(para).strip()
        if t:
            out.append(("p", t))
        para.clear()

    lines = (md or "").replace("\r", "").split("\n")
    i = 0
    cells = lambda l: [c.strip() for c in l.strip().strip("|").split("|")]
    sep = lambda l: "-" in l and all(ch in "|-: " for ch in l.strip())
    while i < len(lines):
        ln = lines[i]
        t = ln.strip()
        if t.startswith("```"):
            flush()
            lang = t[3:].strip().lower()
            code = []
            i += 1
            while i < len(lines) and not lines[i].strip().startswith("```"):
                code.append(lines[i])
                i += 1
            body = "\n".join(code)
            if lang == "chart":
                try:
                    out.append(("chart", json.loads(body)))
                except ValueError:
                    pass
            elif lang in ("svg", "xml", "html") and "<svg" in body:
                out.append(("svg", body[body.find("<svg"):body.rfind("</svg>") + 6]))
            elif lang not in ("draft", "spend", "dine"):
                out.append(("code", body))
        elif t.startswith("<svg"):
            # SVG مكتوب بدون ``` : نجمعه لين </svg> ونحوّله صورة
            flush()
            svg = []
            while i < len(lines):
                svg.append(lines[i])
                if "</svg>" in lines[i]:
                    break
                i += 1
            out.append(("svg", "\n".join(svg)))
        elif t.startswith("|") and i + 1 < len(lines) and sep(lines[i + 1]):
            flush()
            head = cells(t)
            rows = []
            i += 2
            while i < len(lines) and lines[i].strip().startswith("|"):
                rows.append(cells(lines[i]))
                i += 1
            out.append(("table", head, rows))
            continue
        elif t.startswith("#"):
            flush()
            lvl = len(t) - len(t.lstrip("#"))
            out.append(("h", min(lvl, 3), t[lvl:].strip()))
        elif re.match(r"^([-*•])\s+", t):
            flush()
            out.append(("li", re.sub(r"^([-*•])\s+", "", t), ""))
        elif re.match(r"^\d+[.)]\s+", t):
            flush()
            m = re.match(r"^(\d+)[.)]\s+(.*)", t)
            out.append(("li", m.group(2), m.group(1)))
        elif t in ("---", "***"):
            flush()
            out.append(("rule",))
        elif not t:
            flush()
        else:
            para.append(ln)
        i += 1
    flush()
    # كلام عن الملف نفسه («الملف تحت»، «رتبت لك…») ما مكانه داخل الملف
    chatter = re.compile(r"(الملف (تحت|جاهز|بيطلع|راح يطلع|بينحفظ)|رتّ?بت لك|بما إنك تبي|تفضل[^\n]{0,20}(الملف|العرض))")
    out = [b for b in out if not (b[0] == "p" and len(b[1]) < 160 and chatter.search(b[1]))]
    return out


def _runs(text):
    """«**عريض**» → [(نص, عريض؟)] وبدون رموز Markdown."""
    text = re.sub(r"\[([^\]]+)\]\((https?://[^)\s]+)\)", r"\1", text)
    text = re.sub(r"`([^`]+)`", r"\1", text)
    text = re.sub(r"(?<!\*)\*([^*\n]+)\*(?!\*)", r"\1", text)
    parts = re.split(r"(\*\*[^*]+\*\*)", text)
    return [(p[2:-2], True) if p.startswith("**") and p.endswith("**") else (p, False) for p in parts if p]


def _plain(text):
    return "".join(t for t, _ in _runs(text))


def _xnum(s):
    t = re.sub(r"[,\s٬]|ر\.?س|SAR|SR|ريال|%|٪", "", str(s), flags=re.I)
    t = t.translate(str.maketrans("٠١٢٣٤٥٦٧٨٩٫", "0123456789."))
    try:
        return float(t)
    except ValueError:
        return None


def _chart_svg(spec, w=1200, h=720):
    """رسم أعمدة/خط بسيط كـ SVG (يتحول لصورة بـ qlmanage)."""
    labels = [str(x) for x in spec.get("labels") or []]
    series = spec.get("series") or [{"name": "", "values": spec.get("values") or []}]
    vals = [v for s in series for v in (s.get("values") or []) if isinstance(v, (int, float))]
    if not labels or not vals:
        return None
    top = max(max(vals), 0) or 1
    pad_l, pad_r, pad_t, pad_b = 90, 40, 90 if spec.get("title") else 40, 120
    cw, ch = w - pad_l - pad_r, h - pad_t - pad_b
    cols = ["#2b5fb8", "#d9822b", "#1f7a4d", "#b8323a", "#7a4fb8", "#2b9bb8"]
    g = ['<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" viewBox="0 0 %d %d" '
         'font-family="Arial, Geeza Pro, sans-serif"><rect width="100%%" height="100%%" fill="#fff"/>' % (w, h, w, h)]
    if spec.get("title"):
        g.append('<text x="%d" y="52" text-anchor="middle" font-size="34" font-weight="bold" fill="#222">%s</text>'
                 % (w // 2, _xe(str(spec["title"]))))
    for k in range(5):
        y = pad_t + ch - ch * k / 4
        g.append('<line x1="%d" x2="%d" y1="%.1f" y2="%.1f" stroke="#e3e3e3"/>' % (pad_l, w - pad_r, y, y))
        g.append('<text x="%d" y="%.1f" text-anchor="end" font-size="22" fill="#777">%s</text>'
                 % (pad_l - 12, y + 7, "{:,.0f}".format(top * k / 4)))
    n, ns = len(labels), len(series)
    slot = cw / n
    if spec.get("type") == "line":
        for si, s in enumerate(series):
            pts = ["%.1f,%.1f" % (pad_l + slot * (i + .5), pad_t + ch - ch * v / top)
                   for i, v in enumerate((s.get("values") or [])[:n]) if isinstance(v, (int, float))]
            g.append('<polyline points="%s" fill="none" stroke="%s" stroke-width="5"/>' % (" ".join(pts), cols[si % 6]))
    else:
        bw = slot * .7 / ns
        for si, s in enumerate(series):
            for i, v in enumerate((s.get("values") or [])[:n]):
                if not isinstance(v, (int, float)):
                    continue
                bh = ch * max(v, 0) / top
                x = pad_l + slot * i + slot * .15 + bw * si
                g.append('<rect x="%.1f" y="%.1f" width="%.1f" height="%.1f" rx="4" fill="%s"/>'
                         % (x, pad_t + ch - bh, bw, bh, cols[si % 6]))
                if ns == 1:
                    g.append('<text x="%.1f" y="%.1f" text-anchor="middle" font-size="22" fill="#333">%s</text>'
                             % (x + bw / 2, pad_t + ch - bh - 10, "{:,.0f}".format(v)))
    for i, lab in enumerate(labels):
        g.append('<text x="%.1f" y="%d" text-anchor="middle" font-size="22" fill="#444">%s</text>'
                 % (pad_l + slot * (i + .5), pad_t + ch + 40, _xe(lab[:18])))
    if ns > 1:
        for si, s in enumerate(series):
            x = pad_l + si * 220
            g.append('<rect x="%d" y="%d" width="22" height="22" fill="%s"/><text x="%d" y="%d" font-size="22" fill="#444">%s</text>'
                     % (x, h - 40, cols[si % 6], x + 30, h - 21, _xe(str(s.get("name", ""))[:16])))
    g.append("</svg>")
    return "".join(g)


def chart_png(spec):
    """رسم بياني → PNG. لو ما زبط نرجع None ونحط جدول بداله."""
    return svg_png(_chart_svg(spec))


def svg_png(svg):
    """SVG → PNG بـ qlmanage (موجود في كل ماك)."""
    if svg and 'xmlns="http://www.w3.org/2000/svg"' not in svg:
        svg = svg.replace("<svg", '<svg xmlns="http://www.w3.org/2000/svg"', 1)
    if not svg or not shutil.which("qlmanage"):
        return None
    import tempfile
    d = tempfile.mkdtemp(prefix="mosaadi-chart-")
    try:
        p = os.path.join(d, "chart.svg")
        open(p, "w", encoding="utf-8").write(svg)
        subprocess.run(["qlmanage", "-t", "-s", "1200", "-o", d, p], capture_output=True, timeout=30)
        out = p + ".png"
        if os.path.exists(out) and os.path.getsize(out) > 500:
            return open(out, "rb").read()
    except Exception:
        pass
    finally:
        shutil.rmtree(d, ignore_errors=True)
    return None


def _png_size(b):
    """أبعاد صورة PNG أو JPEG."""
    import struct
    try:
        if b[:2] == b"\xff\xd8":
            i = 2
            while i < len(b):
                if b[i] != 0xFF:
                    i += 1
                    continue
                m = b[i + 1]
                if m in (0xC0, 0xC1, 0xC2):
                    h, w = struct.unpack(">HH", b[i + 5:i + 9])
                    return (w, h)
                i += 2 + struct.unpack(">H", b[i + 2:i + 4])[0]
        return struct.unpack(">II", b[16:24])
    except Exception:
        return (1200, 720)


def _ext(b):
    return "jpeg" if b[:2] == b"\xff\xd8" else "png"


def _images(lst):
    """صور المحادثة (base64) اللي يرسلها التطبيق: بحد ٣ صور و ٨ ميقا."""
    out = []
    for x in (lst or [])[:3]:
        try:
            b = base64.b64decode(str(x))
        except Exception:
            continue
        if 100 < len(b) < 8 * 1024 * 1024 and (b[:8] == b"\x89PNG\r\n\x1a\n" or b[:2] == b"\xff\xd8"):
            out.append(b)
    return out


def _chart_table(spec):
    labels = [str(x) for x in spec.get("labels") or []]
    series = spec.get("series") or [{"name": spec.get("unit") or "القيمة", "values": spec.get("values") or []}]
    head = ["البند"] + [str(s.get("name") or "القيمة") for s in series]
    rows = [[lab] + ["{:,.2f}".format(s["values"][i]).rstrip("0").rstrip(".") if i < len(s.get("values") or []) else ""
                     for s in series] for i, lab in enumerate(labels)]
    return head, rows


def _zip(files):
    import io, zipfile
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as z:
        for name, data in files:
            z.writestr(name, data)
    return buf.getvalue()


# ── Word ──
def make_docx(title, md, images=()):
    blocks = md_blocks(md)
    media = []

    def run(t, bold=False, size=None, color=None):
        rtl = "<w:rtl/>" if _AR.search(t) else ""
        rp = '<w:rFonts w:ascii="Arial" w:hAnsi="Arial" w:cs="Arial"/>' + ("<w:b/><w:bCs/>" if bold else "") + \
             (('<w:color w:val="%s"/>' % color) if color else "") + \
             (('<w:sz w:val="%d"/><w:szCs w:val="%d"/>' % (size, size)) if size else "") + rtl
        return '<w:r><w:rPr>%s</w:rPr><w:t xml:space="preserve">%s</w:t></w:r>' % (rp, _xe(t))

    def para(text, style=None, bold=False, size=None, prefix="", color=None, ind=False):
        pp = "<w:bidi/>" + (('<w:pStyle w:val="%s"/>' % style) if style else "") + \
             ('<w:ind w:start="360"/>' if ind else "") + '<w:spacing w:after="120"/>'
        rs = (run(prefix) if prefix else "") + "".join(run(t, bold or b, size, color) for t, b in _runs(text))
        return '<w:p><w:pPr>%s</w:pPr>%s</w:p>' % (pp, rs)

    def table(head, rows):
        n = max([len(head)] + [len(r) for r in rows])
        grid = "".join('<w:gridCol w:w="%d"/>' % (9000 // n) for _ in range(n))

        def tc(t, hdr):
            shade = '<w:shd w:val="clear" w:color="auto" w:fill="EEF1F7"/>' if hdr else ""
            return '<w:tc><w:tcPr><w:tcW w:w="%d" w:type="dxa"/>%s</w:tcPr>%s</w:tc>' % (9000 // n, shade, para(t, bold=hdr))
        trs = '<w:tr><w:trPr><w:tblHeader/></w:trPr>%s</w:tr>' % "".join(tc(head[c] if c < len(head) else "", True) for c in range(n))
        for r in rows:
            trs += "<w:tr>%s</w:tr>" % "".join(tc(r[c] if c < len(r) else "", False) for c in range(n))
        return ('<w:tbl><w:tblPr><w:bidiVisual/><w:tblStyle w:val="TableGrid"/><w:tblW w:w="5000" w:type="pct"/>'
                '<w:tblBorders>' + "".join('<w:%s w:val="single" w:sz="4" w:color="CCCCCC"/>' % e
                                         for e in ("top", "start", "bottom", "end", "insideH", "insideV")) +
                '</w:tblBorders><w:tblCellMar><w:top w:w="60" w:type="dxa"/><w:bottom w:w="60" w:type="dxa"/>'
                '<w:start w:w="100" w:type="dxa"/><w:end w:w="100" w:type="dxa"/></w:tblCellMar></w:tblPr>'
                '<w:tblGrid>%s</w:tblGrid>%s</w:tbl>' % (grid, trs)) + para("")

    def image(png):
        media.append(png)
        k = len(media)
        pw, ph = _png_size(png)
        cx = 5900000
        cy = int(cx * ph / max(pw, 1))
        return ('<w:p><w:pPr><w:jc w:val="center"/></w:pPr><w:r><w:drawing><wp:inline distT="0" distB="0" distL="0" distR="0">'
                '<wp:extent cx="%d" cy="%d"/><wp:docPr id="%d" name="chart%d"/>'
                '<a:graphic xmlns:a="http://schemas.openxmlformats.org/drawingml/2006/main">'
                '<a:graphicData uri="http://schemas.openxmlformats.org/drawingml/2006/picture">'
                '<pic:pic xmlns:pic="http://schemas.openxmlformats.org/drawingml/2006/picture">'
                '<pic:nvPicPr><pic:cNvPr id="%d" name="chart%d.png"/><pic:cNvPicPr/></pic:nvPicPr>'
                '<pic:blipFill><a:blip r:embed="img%d"/><a:stretch><a:fillRect/></a:stretch></pic:blipFill>'
                '<pic:spPr><a:xfrm><a:off x="0" y="0"/><a:ext cx="%d" cy="%d"/></a:xfrm><a:prstGeom prst="rect"><a:avLst/></a:prstGeom></pic:spPr>'
                '</pic:pic></a:graphicData></a:graphic></wp:inline></w:drawing></w:r></w:p>'
                % (cx, cy, k, k, k, k, k, cx, cy))

    body = [para(title, "Title"),
            para(datetime.date.today().strftime("%Y-%m-%d"), color="888888")]
    for im in images:
        body.append(image(im))
    for b in blocks:
        if b[0] == "h":
            body.append(para(b[2], "Heading%d" % b[1]))
        elif b[0] == "p":
            for ln in b[1].split("\n"):
                body.append(para(ln))
        elif b[0] == "li":
            body.append(para(b[1], prefix=(b[2] + ". ") if b[2] else "• ", ind=True))
        elif b[0] == "table":
            body.append(table(b[1], b[2]))
        elif b[0] == "chart":
            png = chart_png(b[1])
            if png:
                body.append(image(png))
            else:
                if b[1].get("title"):
                    body.append(para(str(b[1]["title"]), bold=True))
                body.append(table(*_chart_table(b[1])))
        elif b[0] == "svg":
            png = svg_png(b[1])
            if png:
                body.append(image(png))
        elif b[0] == "code":
            for ln in b[1].split("\n"):
                body.append('<w:p><w:r><w:rPr><w:rFonts w:ascii="Menlo" w:hAnsi="Menlo"/><w:sz w:val="18"/></w:rPr>'
                            '<w:t xml:space="preserve">%s</w:t></w:r></w:p>' % _xe(ln))
        elif b[0] == "rule":
            body.append('<w:p><w:pPr><w:pBdr><w:bottom w:val="single" w:sz="6" w:color="DDDDDD"/></w:pBdr></w:pPr></w:p>')
    doc = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
           '<w:document xmlns:w="http://schemas.openxmlformats.org/wordprocessingml/2006/main" '
           'xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships" '
           'xmlns:wp="http://schemas.openxmlformats.org/drawingml/2006/wordprocessingDrawing">'
           '<w:body>%s<w:sectPr><w:pgSz w:w="11906" w:h="16838"/>'
           '<w:pgMar w:top="1300" w:right="1300" w:bottom="1300" w:left="1300" w:header="600" w:footer="600" w:gutter="0"/>'
           '<w:bidi/></w:sectPr></w:body></w:document>') % "".join(body)
    hs = lambda i, sz, col: ('<w:style w:type="paragraph" w:styleId="Heading%d"><w:name w:val="heading %d"/><w:basedOn w:val="Normal"/>'
                            '<w:next w:val="Normal"/><w:pPr><w:keepNext/><w:spacing w:before="240" w:after="120"/><w:outlineLvl w:val="%d"/></w:pPr>'
                            '<w:rPr><w:b/><w:bCs/><w:color w:val="%s"/><w:sz w:val="%d"/><w:szCs w:val="%d"/></w:rPr></w:style>'
                            % (i, i, i - 1, col, sz, sz))
    styles = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
              '<w:styles xmlns:w="http://schemas.openxmlformats.org/wordprocessingml/2006/main">'
              '<w:docDefaults><w:rPrDefault><w:rPr><w:rFonts w:ascii="Arial" w:hAnsi="Arial" w:cs="Arial"/>'
              '<w:sz w:val="24"/><w:szCs w:val="24"/><w:lang w:val="en-US" w:bidi="ar-SA"/></w:rPr></w:rPrDefault>'
              '<w:pPrDefault><w:pPr><w:bidi/><w:spacing w:after="120" w:line="300" w:lineRule="auto"/></w:pPr></w:pPrDefault></w:docDefaults>'
              '<w:style w:type="paragraph" w:default="1" w:styleId="Normal"><w:name w:val="Normal"/></w:style>'
              '<w:style w:type="paragraph" w:styleId="Title"><w:name w:val="Title"/><w:basedOn w:val="Normal"/>'
              '<w:rPr><w:b/><w:bCs/><w:color w:val="1F2A44"/><w:sz w:val="44"/><w:szCs w:val="44"/></w:rPr></w:style>'
              + hs(1, 34, "2B5FB8") + hs(2, 30, "2B5FB8") + hs(3, 26, "333333") +
              '<w:style w:type="table" w:styleId="TableGrid"><w:name w:val="Table Grid"/></w:style></w:styles>')
    rels = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
            '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
            '<Relationship Id="rSt" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/styles" Target="styles.xml"/>'
            + "".join('<Relationship Id="img%d" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/image" '
                      'Target="media/chart%d.%s"/>' % (k, k, _ext(m)) for k, m in enumerate(media, 1)) + '</Relationships>')
    ct = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
          '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">'
          '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>'
          '<Default Extension="xml" ContentType="application/xml"/><Default Extension="png" ContentType="image/png"/>'
          '<Default Extension="jpeg" ContentType="image/jpeg"/>'
          '<Override PartName="/word/document.xml" ContentType="application/vnd.openxmlformats-officedocument.wordprocessingml.document.main+xml"/>'
          '<Override PartName="/word/styles.xml" ContentType="application/vnd.openxmlformats-officedocument.wordprocessingml.styles+xml"/>'
          '</Types>')
    root = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
            '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
            '<Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" Target="word/document.xml"/>'
            '</Relationships>')
    files = [("[Content_Types].xml", ct), ("_rels/.rels", root), ("word/document.xml", doc),
             ("word/styles.xml", styles), ("word/_rels/document.xml.rels", rels)]
    files += [("word/media/chart%d.%s" % (k + 1, _ext(m)), m) for k, m in enumerate(media)]
    return _zip(files), "%d صورة" % len(media) if media else ""


# ── Excel ──
def _col(i):
    s = ""
    i += 1
    while i:
        i, r = divmod(i - 1, 26)
        s = chr(65 + r) + s
    return s


def make_xlsx(title, md, images=()):
    blocks = md_blocks(md)
    sheets = []   # (اسم, صفوف, رسم؟)
    k = 0
    for b in blocks:
        if b[0] == "table":
            k += 1
            sheets.append(("جدول %d" % k, [b[1]] + b[2], None))
        elif b[0] == "chart":
            head, rows = _chart_table(b[1])
            head[0] = str(b[1].get("title") or "")[:30]
            sheets.append(("رسم %d" % (len([s for s in sheets if s[2]]) + 1),
                           [head] + [[r[0]] + [(_xnum(c) if _xnum(c) is not None else c) for c in r[1:]] for r in rows], b[1]))
    if not sheets:
        rows = [[title]]
        for b in blocks:
            if b[0] in ("h", "p", "li"):
                for ln in (b[2] if b[0] == "h" else b[1]).split("\n"):
                    rows.append([_plain(ln)])
        sheets.append(("المحتوى", rows, None))
    files, wb_sheets, wb_rels, ct_over = [], [], [], []
    charts = 0
    for si, (name, rows, chart) in enumerate(sheets, 1):
        n = max(len(r) for r in rows) if rows else 1
        widths = []
        for c in range(n):
            longest = max((len(str(r[c])) if c < len(r) else 0) for r in rows)
            widths.append(max(10, min(50, longest * 1.3 + 2)))
        cols = "".join('<col min="%d" max="%d" width="%.1f" customWidth="1"/>' % (c + 1, c + 1, w) for c, w in enumerate(widths))
        xr = []
        for ri, r in enumerate(rows, 1):
            cs = []
            for ci, v in enumerate(r):
                ref = "%s%d" % (_col(ci), ri)
                st = ' s="1"' if ri == 1 else ""
                num = v if isinstance(v, (int, float)) else (None if ri == 1 else _xnum(v))
                if num is not None and not (isinstance(v, str) and re.search(r"[A-Za-z؀-ۿ]{2,}", _plain(v))):
                    cs.append('<c r="%s"%s><v>%s</v></c>' % (ref, st, repr(float(num)).rstrip("0").rstrip(".")))
                elif str(v):
                    cs.append('<c r="%s"%s t="inlineStr"><is><t xml:space="preserve">%s</t></is></c>' % (ref, st, _xe(_plain(str(v)))))
            xr.append('<row r="%d">%s</row>' % (ri, "".join(cs)))
        drawing = ""
        if chart is not None and len(rows) > 1:
            charts += 1
            drawing = '<drawing r:id="rD"/>'
            nlab = len(rows) - 1
            sers = ""
            esc_name = "'%s'" % name
            for sj in range(1, n):
                sers += ('<c:ser><c:idx val="%d"/><c:order val="%d"/><c:tx><c:strRef><c:f>%s!$%s$1</c:f></c:strRef></c:tx>'
                         '<c:cat><c:strRef><c:f>%s!$A$2:$A$%d</c:f></c:strRef></c:cat>'
                         '<c:val><c:numRef><c:f>%s!$%s$2:$%s$%d</c:f></c:numRef></c:val></c:ser>'
                         % (sj - 1, sj - 1, esc_name, _col(sj), esc_name, nlab + 1, esc_name, _col(sj), _col(sj), nlab + 1))
            kind = "lineChart" if chart.get("type") == "line" else "barChart"
            extra = '<c:barDir val="col"/><c:grouping val="clustered"/>' if kind == "barChart" else '<c:grouping val="standard"/>'
            cx = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                  '<c:chartSpace xmlns:c="http://schemas.openxmlformats.org/drawingml/2006/chart" '
                  'xmlns:a="http://schemas.openxmlformats.org/drawingml/2006/main" '
                  'xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships"><c:chart>'
                  + (('<c:title><c:tx><c:rich><a:bodyPr/><a:p><a:r><a:t>%s</a:t></a:r></a:p></c:rich></c:tx><c:overlay val="0"/></c:title>'
                      % _xe(str(chart.get("title")))) if chart.get("title") else "") +
                  '<c:autoTitleDeleted val="%d"/><c:plotArea><c:layout/><c:%s>%s<c:varyColors val="0"/>%s'
                  '<c:axId val="1"/><c:axId val="2"/></c:%s>'
                  '<c:catAx><c:axId val="1"/><c:scaling><c:orientation val="maxMin"/></c:scaling><c:delete val="0"/><c:axPos val="b"/><c:crossAx val="2"/></c:catAx>'
                  '<c:valAx><c:axId val="2"/><c:scaling><c:orientation val="minMax"/></c:scaling><c:delete val="0"/><c:axPos val="r"/>'
                  '<c:majorGridlines/><c:numFmt formatCode="#,##0" sourceLinked="0"/><c:crossAx val="1"/></c:valAx></c:plotArea>'
                  '%s<c:plotVisOnly val="1"/></c:chart></c:chartSpace>'
                  % (0 if chart.get("title") else 1, kind, extra, sers, kind,
                     '<c:legend><c:legendPos val="b"/></c:legend>' if n > 2 else ""))
            files.append(("xl/charts/chart%d.xml" % charts, cx))
            files.append(("xl/drawings/drawing%d.xml" % charts,
                          '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                          '<xdr:wsDr xmlns:xdr="http://schemas.openxmlformats.org/drawingml/2006/spreadsheetDrawing" '
                          'xmlns:a="http://schemas.openxmlformats.org/drawingml/2006/main">'
                          '<xdr:twoCellAnchor><xdr:from><xdr:col>%d</xdr:col><xdr:colOff>0</xdr:colOff><xdr:row>1</xdr:row><xdr:rowOff>0</xdr:rowOff></xdr:from>'
                          '<xdr:to><xdr:col>%d</xdr:col><xdr:colOff>0</xdr:colOff><xdr:row>20</xdr:row><xdr:rowOff>0</xdr:rowOff></xdr:to>'
                          '<xdr:graphicFrame macro=""><xdr:nvGraphicFramePr><xdr:cNvPr id="2" name="Chart"/><xdr:cNvGraphicFramePr/></xdr:nvGraphicFramePr>'
                          '<xdr:xfrm><a:off x="0" y="0"/><a:ext cx="0" cy="0"/></xdr:xfrm><a:graphic><a:graphicData uri="http://schemas.openxmlformats.org/drawingml/2006/chart">'
                          '<c:chart xmlns:c="http://schemas.openxmlformats.org/drawingml/2006/chart" '
                          'xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships" r:id="rC"/>'
                          '</a:graphicData></a:graphic></xdr:graphicFrame><xdr:clientData/></xdr:twoCellAnchor></xdr:wsDr>'
                          % (n + 1, n + 9)))
            files.append(("xl/drawings/_rels/drawing%d.xml.rels" % charts,
                          '<?xml version="1.0" encoding="UTF-8" standalone="yes"?><Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
                          '<Relationship Id="rC" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/chart" Target="../charts/chart%d.xml"/>'
                          '</Relationships>' % charts))
            files.append(("xl/worksheets/_rels/sheet%d.xml.rels" % si,
                          '<?xml version="1.0" encoding="UTF-8" standalone="yes"?><Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
                          '<Relationship Id="rD" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/drawing" Target="../drawings/drawing%d.xml"/>'
                          '</Relationships>' % charts))
            ct_over.append('<Override PartName="/xl/charts/chart%d.xml" ContentType="application/vnd.openxmlformats-officedocument.drawingml.chart+xml"/>' % charts)
            ct_over.append('<Override PartName="/xl/drawings/drawing%d.xml" ContentType="application/vnd.openxmlformats-officedocument.drawing+xml"/>' % charts)
        files.append(("xl/worksheets/sheet%d.xml" % si,
                      '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                      '<worksheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main" '
                      'xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships">'
                      '<sheetViews><sheetView workbookViewId="0" rightToLeft="1"><pane ySplit="1" topLeftCell="A2" activePane="bottomLeft" state="frozen"/></sheetView></sheetViews>'
                      '<cols>%s</cols><sheetData>%s</sheetData>%s</worksheet>' % (cols, "".join(xr), drawing)))
        safe = re.sub(r"[\[\]:*?/\\]", "", name)[:31] or "Sheet%d" % si
        wb_sheets.append('<sheet name="%s" sheetId="%d" r:id="rS%d"/>' % (_xe(safe), si, si))
        wb_rels.append('<Relationship Id="rS%d" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/worksheet" Target="worksheets/sheet%d.xml"/>' % (si, si))
        ct_over.append('<Override PartName="/xl/worksheets/sheet%d.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.worksheet+xml"/>' % si)
    files += [
        ("[Content_Types].xml", '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
         '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">'
         '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>'
         '<Default Extension="xml" ContentType="application/xml"/>'
         '<Override PartName="/xl/workbook.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet.main+xml"/>'
         '<Override PartName="/xl/styles.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.styles+xml"/>'
         + "".join(ct_over) + '</Types>'),
        ("_rels/.rels", '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
         '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
         '<Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" Target="xl/workbook.xml"/></Relationships>'),
        ("xl/workbook.xml", '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
         '<workbook xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main" '
         'xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships"><sheets>%s</sheets></workbook>' % "".join(wb_sheets)),
        ("xl/_rels/workbook.xml.rels", '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
         '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">%s'
         '<Relationship Id="rSt" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/styles" Target="styles.xml"/>'
         '</Relationships>' % "".join(wb_rels)),
        ("xl/styles.xml", '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
         '<styleSheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main">'
         '<numFmts count="1"><numFmt numFmtId="164" formatCode="#,##0.##"/></numFmts>'
         '<fonts count="2"><font><sz val="12"/><name val="Arial"/></font><font><b/><sz val="12"/><name val="Arial"/></font></fonts>'
         '<fills count="3"><fill><patternFill patternType="none"/></fill><fill><patternFill patternType="gray125"/></fill>'
         '<fill><patternFill patternType="solid"><fgColor rgb="FFEEF1F7"/><bgColor indexed="64"/></patternFill></fill></fills>'
         '<borders count="1"><border><left/><right/><top/><bottom/><diagonal/></border></borders>'
         '<cellStyleXfs count="1"><xf numFmtId="0" fontId="0" fillId="0" borderId="0"/></cellStyleXfs>'
         '<cellXfs count="2"><xf numFmtId="0" fontId="0" fillId="0" borderId="0" xfId="0"/>'
         '<xf numFmtId="0" fontId="1" fillId="2" borderId="0" xfId="0" applyFont="1" applyFill="1"/></cellXfs>'
         '</styleSheet>'),
    ]
    return _zip(files), "%d ورقة" % len(sheets)


# ── PowerPoint ──
_P_NS = ('xmlns:a="http://schemas.openxmlformats.org/drawingml/2006/main" '
         'xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships" '
         'xmlns:p="http://schemas.openxmlformats.org/presentationml/2006/main"')
_SW, _SH = 12192000, 6858000


def _ptxt(text, size=2000, bold=False, color="222222", bullet=False, algn="r"):
    rs = "".join('<a:r><a:rPr lang="%s" sz="%d" b="%d" dirty="0"><a:solidFill><a:srgbClr val="%s"/></a:solidFill>'
                 '<a:latin typeface="Arial"/><a:cs typeface="Arial"/></a:rPr><a:t>%s</a:t></a:r>'
                 % ("ar-SA" if _AR.search(t) else "en-US", size, 1 if (bold or b) else 0, color, _xe(t))
                 for t, b in _runs(text))
    bu = '<a:buFont typeface="Arial"/><a:buChar char="•"/>' if bullet else "<a:buNone/>"
    mar = ' marR="342900" indent="-342900"' if bullet else ""
    return '<a:p><a:pPr rtl="%d" algn="%s"%s>%s</a:pPr>%s</a:p>' % (1 if algn == "r" else 0, algn, mar, bu, rs or "<a:endParaRPr/>")


def _psp(i, x, y, w, h, paras, fill=None):
    f = '<a:solidFill><a:srgbClr val="%s"/></a:solidFill>' % fill if fill else "<a:noFill/>"
    return ('<p:sp><p:nvSpPr><p:cNvPr id="%d" name="t%d"/><p:cNvSpPr txBox="1"/><p:nvPr/></p:nvSpPr>'
            '<p:spPr><a:xfrm><a:off x="%d" y="%d"/><a:ext cx="%d" cy="%d"/></a:xfrm><a:prstGeom prst="rect"><a:avLst/></a:prstGeom>%s</p:spPr>'
            '<p:txBody><a:bodyPr wrap="square" lIns="91440" rIns="91440"><a:normAutofit/></a:bodyPr><a:lstStyle/>%s</p:txBody></p:sp>'
            % (i, i, x, y, w, h, f, paras))


def _ptable(i, x, y, w, head, rows):
    n = max([len(head)] + [len(r) for r in rows])
    rh = 420000
    cell = lambda t, hdr: ('<a:tc><a:txBody><a:bodyPr/><a:lstStyle/>%s</a:txBody><a:tcPr marL="91440" marR="91440">%s</a:tcPr></a:tc>'
                           % (_ptxt(t, 1400, hdr), '<a:solidFill><a:srgbClr val="%s"/></a:solidFill>' % ("E7ECF5" if hdr else "FFFFFF")))
    trs = '<a:tr h="%d">%s</a:tr>' % (rh, "".join(cell(head[c] if c < len(head) else "", True) for c in range(n)))
    for r in rows[:12]:
        trs += '<a:tr h="%d">%s</a:tr>' % (rh, "".join(cell(r[c] if c < len(r) else "", False) for c in range(n)))
    grid = "".join('<a:gridCol w="%d"/>' % (w // n) for _ in range(n))
    return ('<p:graphicFrame><p:nvGraphicFramePr><p:cNvPr id="%d" name="tbl%d"/><p:cNvGraphicFramePr><a:graphicFrameLocks noGrp="1"/></p:cNvGraphicFramePr><p:nvPr/></p:nvGraphicFramePr>'
            '<p:xfrm><a:off x="%d" y="%d"/><a:ext cx="%d" cy="%d"/></p:xfrm><a:graphic><a:graphicData uri="http://schemas.openxmlformats.org/drawingml/2006/table">'
            '<a:tbl><a:tblPr firstRow="1" rtl="1"/><a:tblGrid>%s</a:tblGrid>%s</a:tbl></a:graphicData></a:graphic></p:graphicFrame>'
            % (i, i, x, y, w, rh * (min(len(rows), 12) + 1), grid, trs))


def _ppic(i, x, y, w, h, rid):
    return ('<p:pic><p:nvPicPr><p:cNvPr id="%d" name="img%d"/><p:cNvPicPr><a:picLocks noChangeAspect="1"/></p:cNvPicPr><p:nvPr/></p:nvPicPr>'
            '<p:blipFill><a:blip r:embed="%s"/><a:stretch><a:fillRect/></a:stretch></p:blipFill>'
            '<p:spPr><a:xfrm><a:off x="%d" y="%d"/><a:ext cx="%d" cy="%d"/></a:xfrm><a:prstGeom prst="rect"><a:avLst/></a:prstGeom></p:spPr></p:pic>'
            % (i, i, rid, x, y, w, h))


def make_pptx(title, md, images=()):
    blocks = md_blocks(md)
    # الكلام قبل أول عنوان (مقدمة الرد) ما يحتاج شريحة لو فيه عناوين
    if any(b[0] == "h" for b in blocks):
        first = next(k for k, b in enumerate(blocks) if b[0] == "h")
        blocks = [b for k, b in enumerate(blocks) if k >= first or b[0] not in ("p", "li")]
    accent = "C4512B"
    # نقسم المحتوى لشرايح: كل عنوان يبدأ شريحة
    groups, cur = [], None
    for b in blocks:
        if b[0] == "h":
            cur = {"title": _plain(b[2]), "items": []}
            groups.append(cur)
        else:
            if cur is None:
                cur = {"title": title, "items": []}
                groups.append(cur)
            cur["items"].append(b)
    slides, media = [], []
    M = 600000
    # شريحة العنوان
    slides.append((_psp(2, M, 2300000, _SW - 2 * M, 1300000, _ptxt(title, 4400, True, "FFFFFF")) +
                   _psp(3, M, 3600000, _SW - 2 * M, 600000, _ptxt(datetime.date.today().strftime("%Y-%m-%d"), 1800, False, "FBE3DA")),
                   [], accent))
    # صور المحادثة (اللي رسمها مساعدي): كل صورة شريحة
    for im in images:
        media.append(im)
        rid = "rI%d" % len(media)
        pw, ph = _png_size(im)
        hh = _SH - 2 * 400000
        ww = min(int(hh * pw / max(ph, 1)), _SW - 2 * M)
        hh = int(ww * ph / max(pw, 1))
        slides.append((_ppic(2, (_SW - ww) // 2, (_SH - hh) // 2, ww, hh, rid), [(rid, len(media))], "111111"))
    for g in groups:
        text_items = [b for b in g["items"] if b[0] in ("p", "li")]   # الكود ما يصير شريحة
        tables = [b for b in g["items"] if b[0] == "table"]
        charts = [b for b in g["items"] if b[0] in ("chart", "svg")]
        lines = []
        for b in text_items:
            if b[0] == "li":
                lines.append((b[2] + ". " + b[1], False) if b[2] else (b[1], True))
            else:
                lines += [(x, True) for x in b[1].split("\n") if x.strip()]
        chunks = [lines[k:k + 7] for k in range(0, len(lines), 7)] or [[]]
        for ci, chunk in enumerate(chunks):
            head = _psp(2, M, 350000, _SW - 2 * M, 900000, _ptxt(g["title"] + (" (تابع)" if ci else ""), 3000, True, accent))
            rest, rels, idn = "", [], 4
            y = 1350000
            if chunk:
                h = min(450000 * len(chunk) + 200000, 4800000)
                rest += _psp(3, M, y, _SW - 2 * M, h, "".join(_ptxt(l, 2000, bullet=bu) for l, bu in chunk))
                y += h + 150000
            if ci == len(chunks) - 1:
                for t in tables:
                    rest += _ptable(idn, M, y, _SW - 2 * M, t[1], t[2])
                    idn += 1
                    y += 420000 * (min(len(t[2]), 12) + 1) + 200000
                for c in charts:
                    png = chart_png(c[1]) if c[0] == "chart" else svg_png(c[1])
                    if png is None and c[0] == "svg":
                        continue
                    if png:
                        media.append(png)
                        rid = "rI%d" % len(media)
                        rels.append((rid, len(media)))
                        pw, ph = _png_size(png)
                        hh = max(_SH - y - 300000, 2000000)
                        ww = min(int(hh * pw / max(ph, 1)), _SW - 2 * M)
                        hh = int(ww * ph / max(pw, 1))
                        rest += _ppic(idn, (_SW - ww) // 2, y, ww, hh, rid)
                    else:
                        hd, rw = _chart_table(c[1])
                        rest += _ptable(idn, M, y, _SW - 2 * M, hd, rw)
                    idn += 1
                    y += 2400000
            slides.append((head + rest, rels, None))
    files, sld_ids, pres_rels, ct = [], [], [], []
    for si, (shapes, rels, bg) in enumerate(slides, 1):
        bgx = ('<p:bg><p:bgPr><a:solidFill><a:srgbClr val="%s"/></a:solidFill><a:effectLst/></p:bgPr></p:bg>' % bg) if bg else ""
        files.append(("ppt/slides/slide%d.xml" % si,
                      '<?xml version="1.0" encoding="UTF-8" standalone="yes"?><p:sld %s><p:cSld>%s<p:spTree>'
                      '<p:nvGrpSpPr><p:cNvPr id="1" name=""/><p:cNvGrpSpPr/><p:nvPr/></p:nvGrpSpPr>'
                      '<p:grpSpPr><a:xfrm><a:off x="0" y="0"/><a:ext cx="0" cy="0"/><a:chOff x="0" y="0"/><a:chExt cx="0" cy="0"/></a:xfrm></p:grpSpPr>'
                      '%s</p:spTree></p:cSld><p:clrMapOvr><a:masterClrMapping/></p:clrMapOvr></p:sld>' % (_P_NS, bgx, shapes)))
        files.append(("ppt/slides/_rels/slide%d.xml.rels" % si,
                      '<?xml version="1.0" encoding="UTF-8" standalone="yes"?><Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
                      '<Relationship Id="rL" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/slideLayout" Target="../slideLayouts/slideLayout1.xml"/>'
                      + "".join('<Relationship Id="%s" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/image" Target="../media/img%d.%s"/>'
                                % (r[0], r[1], _ext(media[r[1] - 1])) for r in rels) + '</Relationships>'))
        sld_ids.append('<p:sldId id="%d" r:id="rS%d"/>' % (255 + si, si))
        pres_rels.append('<Relationship Id="rS%d" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/slide" Target="slides/slide%d.xml"/>' % (si, si))
        ct.append('<Override PartName="/ppt/slides/slide%d.xml" ContentType="application/vnd.openxmlformats-officedocument.presentationml.slide+xml"/>' % si)
    files += [("ppt/media/img%d.%s" % (k + 1, _ext(m)), m) for k, m in enumerate(media)]
    empty_tree = ('<p:spTree><p:nvGrpSpPr><p:cNvPr id="1" name=""/><p:cNvGrpSpPr/><p:nvPr/></p:nvGrpSpPr>'
                  '<p:grpSpPr><a:xfrm><a:off x="0" y="0"/><a:ext cx="0" cy="0"/><a:chOff x="0" y="0"/><a:chExt cx="0" cy="0"/></a:xfrm></p:grpSpPr></p:spTree>')
    clr = ''.join('<a:%s><a:srgbClr val="%s"/></a:%s>' % (k, v, k) for k, v in
                  [("dk1", "000000"), ("lt1", "FFFFFF"), ("dk2", "1F2A44"), ("lt2", "EEECE1"), ("accent1", "C4512B"),
                   ("accent2", "2B5FB8"), ("accent3", "1F7A4D"), ("accent4", "B8323A"), ("accent5", "7A4FB8"),
                   ("accent6", "2B9BB8"), ("hlink", "2B5FB8"), ("folHlink", "7A4FB8")])
    fill3 = '<a:solidFill><a:schemeClr val="phClr"/></a:solidFill>' * 3
    ln3 = '<a:ln w="9525"><a:solidFill><a:schemeClr val="phClr"/></a:solidFill></a:ln>' * 3
    theme = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?><a:theme xmlns:a="http://schemas.openxmlformats.org/drawingml/2006/main" name="mosaadi">'
             '<a:themeElements><a:clrScheme name="mosaadi">%s</a:clrScheme>'
             '<a:fontScheme name="mosaadi"><a:majorFont><a:latin typeface="Arial"/><a:ea typeface=""/><a:cs typeface="Arial"/></a:majorFont>'
             '<a:minorFont><a:latin typeface="Arial"/><a:ea typeface=""/><a:cs typeface="Arial"/></a:minorFont></a:fontScheme>'
             '<a:fmtScheme name="mosaadi"><a:fillStyleLst>%s</a:fillStyleLst><a:lnStyleLst>%s</a:lnStyleLst>'
             '<a:effectStyleLst><a:effectStyle><a:effectLst/></a:effectStyle><a:effectStyle><a:effectLst/></a:effectStyle><a:effectStyle><a:effectLst/></a:effectStyle></a:effectStyleLst>'
             '<a:bgFillStyleLst>%s</a:bgFillStyleLst></a:fmtScheme></a:themeElements></a:theme>' % (clr, fill3, ln3, fill3))
    files += [
        ("[Content_Types].xml", '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
         '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">'
         '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>'
         '<Default Extension="xml" ContentType="application/xml"/><Default Extension="png" ContentType="image/png"/>'
         '<Default Extension="jpeg" ContentType="image/jpeg"/>'
         '<Override PartName="/ppt/presentation.xml" ContentType="application/vnd.openxmlformats-officedocument.presentationml.presentation.main+xml"/>'
         '<Override PartName="/ppt/slideMasters/slideMaster1.xml" ContentType="application/vnd.openxmlformats-officedocument.presentationml.slideMaster+xml"/>'
         '<Override PartName="/ppt/slideLayouts/slideLayout1.xml" ContentType="application/vnd.openxmlformats-officedocument.presentationml.slideLayout+xml"/>'
         '<Override PartName="/ppt/theme/theme1.xml" ContentType="application/vnd.openxmlformats-officedocument.theme+xml"/>'
         + "".join(ct) + '</Types>'),
        ("_rels/.rels", '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
         '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
         '<Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" Target="ppt/presentation.xml"/></Relationships>'),
        ("ppt/presentation.xml", '<?xml version="1.0" encoding="UTF-8" standalone="yes"?><p:presentation %s>'
         '<p:sldMasterIdLst><p:sldMasterId id="2147483648" r:id="rM"/></p:sldMasterIdLst><p:sldIdLst>%s</p:sldIdLst>'
         '<p:sldSz cx="%d" cy="%d"/><p:notesSz cx="6858000" cy="9144000"/></p:presentation>' % (_P_NS, "".join(sld_ids), _SW, _SH)),
        ("ppt/_rels/presentation.xml.rels", '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
         '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
         '<Relationship Id="rM" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/slideMaster" Target="slideMasters/slideMaster1.xml"/>'
         '<Relationship Id="rT" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/theme" Target="theme/theme1.xml"/>%s</Relationships>'
         % "".join(pres_rels)),
        ("ppt/slideMasters/slideMaster1.xml", '<?xml version="1.0" encoding="UTF-8" standalone="yes"?><p:sldMaster %s>'
         '<p:cSld><p:bg><p:bgRef idx="1001"><a:schemeClr val="bg1"/></p:bgRef></p:bg>%s</p:cSld>'
         '<p:clrMap bg1="lt1" tx1="dk1" bg2="lt2" tx2="dk2" accent1="accent1" accent2="accent2" accent3="accent3" accent4="accent4" accent5="accent5" accent6="accent6" hlink="hlink" folHlink="folHlink"/>'
         '<p:sldLayoutIdLst><p:sldLayoutId id="2147483649" r:id="rL"/></p:sldLayoutIdLst></p:sldMaster>' % (_P_NS, empty_tree)),
        ("ppt/slideMasters/_rels/slideMaster1.xml.rels", '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
         '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
         '<Relationship Id="rL" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/slideLayout" Target="../slideLayouts/slideLayout1.xml"/>'
         '<Relationship Id="rT" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/theme" Target="../theme/theme1.xml"/></Relationships>'),
        ("ppt/slideLayouts/slideLayout1.xml", '<?xml version="1.0" encoding="UTF-8" standalone="yes"?><p:sldLayout %s type="blank" preserve="1">'
         '<p:cSld name="Blank">%s</p:cSld><p:clrMapOvr><a:masterClrMapping/></p:clrMapOvr></p:sldLayout>' % (_P_NS, empty_tree)),
        ("ppt/slideLayouts/_rels/slideLayout1.xml.rels", '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
         '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
         '<Relationship Id="rM" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/slideMaster" Target="../slideMasters/slideMaster1.xml"/></Relationships>'),
        ("ppt/theme/theme1.xml", theme),
    ]
    return _zip(files), "%d شرايح" % len(slides)


EXPORT_FMT = {
    "docx": (make_docx, "application/vnd.openxmlformats-officedocument.wordprocessingml.document", "وورد"),
    "xlsx": (make_xlsx, "application/vnd.openxmlformats-officedocument.spreadsheetml.sheet", "إكسل"),
    "pptx": (make_pptx, "application/vnd.openxmlformats-officedocument.presentationml.presentation", "بوربوينت"),
}


def export_name(title, ext):
    t = re.sub(r"[\\/:*?\"<>|\n\r\t]+", " ", title or "").strip()[:50] or "مساعدي"
    return re.sub(r"\s+", "-", t) + "." + ext


# ── تقويم iCloud (CalDAV) ──
# - للمالك بس. الإيميل وكلمة السر الخاصة بالتطبيق في icloud.json (600) على الماك، وما ترجع للتطبيق أبداً.
# - الربط من الطرفية على الماك: python3 gateway.py icloud-link
# - تنبيه قبل الموعد بالمدة اللي يختارها (تشيك كل ٥ دقايق).
ICLOUD = os.path.join(HOME, "icloud.json")
CAL_STATE = os.path.join(HOME, "cal_reminded.json")
_CAL_LOCK = threading.Lock()
DAV_NS = {"d": "DAV:", "c": "urn:ietf:params:xml:ns:caldav", "a": "http://apple.com/ns/ical/"}


def ical_load():
    return load(ICLOUD, {})


def ical_save(d):
    save(ICLOUD, d)
    try:
        os.chmod(ICLOUD, 0o600)
    except OSError:
        pass


def dav(method, url, body=None, depth=None, auth=None, ctype="application/xml; charset=utf-8", extra=None, timeout=30):
    """طلب WebDAV، ويلحق التحويلات بنفسه (urllib ما يلحقها لـ PROPFIND/REPORT)."""
    import xml.etree.ElementTree as ET  # noqa
    for _ in range(5):
        h = {"Authorization": "Basic " + base64.b64encode(("%s:%s" % auth).encode()).decode(), "User-Agent": "mosaadi"}
        if body is not None:
            h["Content-Type"] = ctype
        if depth is not None:
            h["Depth"] = str(depth)
        h.update(extra or {})
        req = urllib.request.Request(url, data=body.encode() if isinstance(body, str) else body, headers=h, method=method)
        try:
            r = urllib.request.build_opener(_NoRedirect).open(req, timeout=timeout)
            return r.status, r.read(), url
        except urllib.error.HTTPError as e:
            if e.code in (301, 302, 307, 308) and e.headers.get("Location"):
                url = urllib.parse.urljoin(url, e.headers["Location"])
                continue
            if e.code == 401:
                raise RuntimeError("iCloud رفض الدخول. تأكد من الإيميل وكلمة السر الخاصة بالتطبيق (مو كلمة سر حسابك).")
            raise RuntimeError("iCloud رجّع %d" % e.code)
    raise RuntimeError("تحويلات كثيرة من iCloud")


class _NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *a, **k):
        return None


def _dav_x(data):
    import xml.etree.ElementTree as ET
    return ET.fromstring(data)


def ical_discover(user, pw):
    """يلقى بيت التقاويم وقائمتها."""
    auth = (user, pw)
    body = ('<?xml version="1.0"?><d:propfind xmlns:d="DAV:"><d:prop><d:current-user-principal/></d:prop></d:propfind>')
    _, data, url = dav("PROPFIND", "https://caldav.icloud.com/", body, 0, auth)
    p = _dav_x(data).find(".//d:current-user-principal/d:href", DAV_NS)
    if p is None:
        raise RuntimeError("ما لقيت حسابك في iCloud")
    principal = urllib.parse.urljoin(url, p.text.strip())
    body = ('<?xml version="1.0"?><d:propfind xmlns:d="DAV:" xmlns:c="urn:ietf:params:xml:ns:caldav">'
            '<d:prop><c:calendar-home-set/></d:prop></d:propfind>')
    _, data, url = dav("PROPFIND", principal, body, 0, auth)
    h = _dav_x(data).find(".//c:calendar-home-set/d:href", DAV_NS)
    if h is None:
        raise RuntimeError("ما لقيت التقاويم في iCloud")
    home = urllib.parse.urljoin(url, h.text.strip())
    return home, ical_list(home, auth)


def ical_list(home, auth):
    body = ('<?xml version="1.0"?><d:propfind xmlns:d="DAV:" xmlns:c="urn:ietf:params:xml:ns:caldav">'
            '<d:prop><d:displayname/><d:resourcetype/><c:supported-calendar-component-set/></d:prop></d:propfind>')
    _, data, url = dav("PROPFIND", home, body, 1, auth)
    out = []
    for r in _dav_x(data).findall("d:response", DAV_NS):
        href = r.findtext("d:href", "", DAV_NS).strip()
        if r.find(".//d:resourcetype/c:calendar", DAV_NS) is None:
            continue
        comps = [x.get("name") for x in r.findall(".//c:supported-calendar-component-set/c:comp", DAV_NS)]
        if comps and "VEVENT" not in comps:
            continue   # التذكيرات (VTODO) مو مواعيد
        name = r.findtext(".//d:displayname", "", DAV_NS).strip() or "تقويم"
        out.append({"id": urllib.parse.urljoin(url, href), "name": name[:60]})
    return out


def _ics_unfold(text):
    return re.sub(r"\r?\n[ \t]", "", text).splitlines()


def _ics_text(v):
    return v.replace("\\n", "\n").replace("\\N", "\n").replace("\\,", ",").replace("\\;", ";").replace("\\\\", "\\")


def _ics_time(params, v):
    """يرجع (وقت محلي, طول اليوم؟)."""
    v = v.strip()
    if "VALUE=DATE" in params.upper() or re.fullmatch(r"\d{8}", v):
        d = datetime.datetime.strptime(v[:8], "%Y%m%d")
        return d, True
    if v.endswith("Z"):
        t = datetime.datetime.strptime(v, "%Y%m%dT%H%M%SZ").replace(tzinfo=datetime.timezone.utc)
        return t.astimezone().replace(tzinfo=None), False
    t = datetime.datetime.strptime(v[:15], "%Y%m%dT%H%M%S")
    m = re.search(r"TZID=([^;:]+)", params)
    if m:
        try:
            from zoneinfo import ZoneInfo
            return t.replace(tzinfo=ZoneInfo(m.group(1).strip('"'))).astimezone().replace(tzinfo=None), False
        except Exception:
            pass
    return t, False


def ics_events(text):
    evs, cur = [], None
    for line in _ics_unfold(text):
        if line == "BEGIN:VEVENT":
            cur = {}
        elif line == "END:VEVENT" and cur is not None:
            if cur.get("start") and cur.get("status") != "CANCELLED":
                evs.append(cur)
            cur = None
        elif cur is not None and ":" in line:
            k, v = line.split(":", 1)
            name, _, params = k.partition(";")
            name = name.upper()
            try:
                if name == "DTSTART":
                    cur["start"], cur["all_day"] = _ics_time(params, v)
                elif name == "DTEND":
                    cur["end"], _ = _ics_time(params, v)
                elif name == "SUMMARY":
                    cur["title"] = _ics_text(v)[:200]
                elif name == "LOCATION":
                    cur["location"] = _ics_text(v)[:200]
                elif name == "UID":
                    cur["uid"] = v.strip()[:200]
                elif name == "STATUS":
                    cur["status"] = v.strip().upper()
            except ValueError:
                pass
    return evs


def ical_events(start, end, cfg=None):
    """مواعيد iCloud بين وقتين محليين (datetime)، من التقاويم المختارة، مع المتكررة."""
    cfg = cfg or ical_load()
    if not cfg.get("user"):
        return []
    auth = (cfg["user"], cfg["pass"])
    on = set(cfg.get("on") or [c["id"] for c in cfg.get("cals", [])])
    zs = lambda d: d.astimezone(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    body = ('<?xml version="1.0"?><c:calendar-query xmlns:d="DAV:" xmlns:c="urn:ietf:params:xml:ns:caldav">'
            '<d:prop><c:calendar-data><c:expand start="%s" end="%s"/></c:calendar-data></d:prop>'
            '<c:filter><c:comp-filter name="VCALENDAR"><c:comp-filter name="VEVENT">'
            '<c:time-range start="%s" end="%s"/></c:comp-filter></c:comp-filter></c:filter></c:calendar-query>'
            ) % (zs(start.astimezone()), zs(end.astimezone()), zs(start.astimezone()), zs(end.astimezone()))
    out = []
    for c in cfg.get("cals", []):
        if c["id"] not in on:
            continue
        try:
            _, data, _ = dav("REPORT", c["id"], body, 1, auth)
        except Exception as e:
            sys.stderr.write("icloud %s: %s\n" % (c["name"], e))
            continue
        for r in _dav_x(data).findall(".//c:calendar-data", DAV_NS):
            for e in ics_events(r.text or ""):
                s = e["start"]
                en = e.get("end") or (s + datetime.timedelta(days=1) if e["all_day"] else s)
                if en <= start or s >= end:
                    continue
                out.append({"title": e.get("title") or "(بدون عنوان)", "location": e.get("location", ""),
                            "all_day": e["all_day"], "start": s.strftime("%Y-%m-%dT%H:%M"),
                            "end": en.strftime("%Y-%m-%dT%H:%M"), "calendar": c["name"],
                            "uid": e.get("uid", "")})
    out.sort(key=lambda x: x["start"])
    seen, uniq = set(), []
    for e in out:
        k = (e["uid"] or e["title"], e["start"])
        if k not in seen:
            seen.add(k)
            uniq.append(e)
    return uniq[:300]


def _ics_esc(s):
    return str(s).replace("\\", "\\\\").replace(";", "\\;").replace(",", "\\,").replace("\n", "\\n")


def ical_add(ev, cfg=None):
    cfg = cfg or ical_load()
    if not cfg.get("user"):
        raise RuntimeError("iCloud مو مربوط")
    cal = cfg.get("add_to") or (cfg.get("cals") or [{}])[0].get("id")
    if not cal:
        raise RuntimeError("ما فيه تقويم في iCloud")
    uid = "%s@mosaadi" % secrets.token_hex(12)
    s = datetime.datetime.strptime(ev["start"][:16], "%Y-%m-%dT%H:%M")
    try:
        e = datetime.datetime.strptime((ev.get("end") or "")[:16], "%Y-%m-%dT%H:%M")
    except ValueError:
        e = s + datetime.timedelta(hours=1)
    if e <= s:
        e = s + datetime.timedelta(hours=1)
    utc = lambda d: d.astimezone().astimezone(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    if ev.get("all_day"):
        span = "DTSTART;VALUE=DATE:%s\r\nDTEND;VALUE=DATE:%s\r\n" % (
            s.strftime("%Y%m%d"), (s + datetime.timedelta(days=1)).strftime("%Y%m%d"))
    else:
        span = "DTSTART:%s\r\nDTEND:%s\r\n" % (utc(s), utc(e))
    lines = ["BEGIN:VCALENDAR", "VERSION:2.0", "PRODID:-//mosaadi//AR", "BEGIN:VEVENT", "UID:" + uid,
             "DTSTAMP:" + datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ"),
             "SUMMARY:" + _ics_esc(str(ev.get("title") or "موعد")[:200])]
    if ev.get("location"):
        lines.append("LOCATION:" + _ics_esc(str(ev["location"])[:200]))
    if ev.get("notes"):
        lines.append("DESCRIPTION:" + _ics_esc(str(ev["notes"])[:2000]))
    ics = "\r\n".join(lines) + "\r\n" + span + "END:VEVENT\r\nEND:VCALENDAR\r\n"
    dav("PUT", cal.rstrip("/") + "/" + uid.split("@")[0] + ".ics", ics, None, (cfg["user"], cfg["pass"]),
        ctype="text/calendar; charset=utf-8", extra={"If-None-Match": "*"})
    return next((c["name"] for c in cfg.get("cals", []) if c["id"] == cal), "iCloud")


def ical_public(cfg):
    u = cfg.get("user", "")
    masked = (u[:min(2, u.find("@"))] + "•••" + u[u.find("@"):]) if "@" in u else ""
    on = cfg.get("on") or [c["id"] for c in cfg.get("cals", [])]
    return {"linked": bool(u), "user": masked, "add_to": cfg.get("add_to") or "",
            "remind": int(cfg.get("remind", 30)),
            "calendars": [{"id": c["id"], "name": c["name"], "on": c["id"] in on} for c in cfg.get("cals", [])]}


def cal_tick():
    """تنبيه قبل الموعد: كل ٥ دقايق نشوف الساعات الجاية."""
    cfg = ical_load()
    lead = int(cfg.get("remind", 30))
    if not cfg.get("user") or lead <= 0:
        return
    owners = [u["id"] for u in load(USERS, {"users": []})["users"] if u.get("role") == "owner"]
    if not owners:
        return
    now = datetime.datetime.now()
    sent = load(CAL_STATE, {})
    sent = {k: v for k, v in sent.items() if v > time.time() - 3 * 86400}
    for e in ical_events(now - datetime.timedelta(hours=1), now + datetime.timedelta(hours=26), cfg):
        s = datetime.datetime.strptime(e["start"], "%Y-%m-%dT%H:%M")
        if e["all_day"]:
            at = s.replace(hour=8)          # موعد طول اليوم: نذكّر الساعة ٨ الصبح
            body = "اليوم · " + e["title"]
        else:
            at = s - datetime.timedelta(minutes=lead)
            mins = int((s - now).total_seconds() // 60)
            when = "بعد %d دقيقة" % mins if mins < 60 else "بعد %s ساعة" % round(mins / 60, 1)
            body = "%s · %s" % (e["title"], s.strftime("%H:%M")) + (" · " + e["location"] if e["location"] else "")
        key = "%s|%s" % (e["uid"] or e["title"], e["start"])
        if key in sent or not (at <= now < (s if not e["all_day"] else s + datetime.timedelta(days=1))):
            continue
        title = "موعد اليوم" if e["all_day"] else "موعد " + when
        for uid in owners:
            send_push(uid, title, body, {"type": "calendar"})
        sent[key] = time.time()
    save(CAL_STATE, sent)


def cal_worker():
    while True:
        time.sleep(300)
        try:
            with _CAL_LOCK:
                cal_tick()
        except Exception as e:
            sys.stderr.write("calendar: %s\n" % e)


# ─────────── الأوامر ───────────

def main():
    os.makedirs(HOME, exist_ok=True)
    cmd = sys.argv[1] if len(sys.argv) > 1 else "serve"

    if cmd == "serve":
        cfg = load(CONFIG, {})
        host, port = cfg.get("host", "0.0.0.0"), int(cfg.get("port", 11500))
        server = ThreadingHTTPServer((host, port), Gateway)
        server.daemon_threads = True
        threading.Thread(target=learn_worker, daemon=True).start()
        threading.Thread(target=brief_worker, daemon=True).start()
        threading.Thread(target=embed_worker, daemon=True).start()
        threading.Thread(target=tidy_worker, daemon=True).start()
        threading.Thread(target=task_worker, daemon=True).start()
        _load_pending()
        threading.Thread(target=kuma_watcher, daemon=True).start()
        threading.Thread(target=reboot_remind_worker, daemon=True).start()
        threading.Thread(target=assist_worker, daemon=True).start()
        threading.Thread(target=booking_worker, daemon=True).start()
        threading.Thread(target=email_quick_worker, daemon=True).start()
        threading.Thread(target=live_worker, daemon=True).start()
        threading.Thread(target=t17_worker, daemon=True).start()
        threading.Thread(target=spend_worker, daemon=True).start()
        threading.Thread(target=cal_worker, daemon=True).start()
        # شحنات قديمة انسوت من رسايل قديمة: نشيلها مرة وحدة
        for _u in load(USERS, {"users": []})["users"]:
            try:
                ship_sms(_u["id"], [])
            except Exception:
                pass
        print("البوابة شغالة على %s:%d" % (host, port), flush=True)
        server.serve_forever()

    elif cmd == "icloud-link":
        import getpass
        print("\n  ربط تقويم iCloud (مرة وحدة)")
        print("  سوّ كلمة سر خاصة بالتطبيق من: https://account.apple.com ← تسجيل الدخول والأمان ← كلمات السر الخاصة بالتطبيقات\n")
        user = input("  إيميل Apple ID: ").strip()
        pw = getpass.getpass("  كلمة السر الخاصة بالتطبيق (xxxx-xxxx-xxxx-xxxx): ").strip()
        try:
            home, cals = ical_discover(user, pw)
        except Exception as e:
            print("  ما زبط: %s" % e)
            sys.exit(1)
        ical_save({"user": user, "pass": pw, "home": home, "cals": cals, "on": [c["id"] for c in cals],
                   "add_to": cals[0]["id"] if cals else "", "remind": 30})
        print("\n  تم ✓ لقيت %d تقويم: %s" % (len(cals), "، ".join(c["name"] for c in cals)))
        print("  اختر التقاويم ووين تنحفظ المواعيد من التطبيق: الإعدادات ← التقويم.\n")

    elif cmd == "icloud-unlink":
        ical_save({})
        print("تم ✓ انشال ربط iCloud. احذف الكلمة من account.apple.com بعد.")

    elif cmd == "version":
        print(VERSION)

    elif cmd == "push-setup":
        if len(sys.argv) < 5:
            print("الاستخدام: python3 gateway.py push-setup ~/Downloads/AuthKey_XXXX.p8 <Key ID> <Team ID>")
            sys.exit(1)
        src = os.path.expanduser(sys.argv[2])
        if not os.path.exists(src):
            print("ما لقيت الملف: " + src)
            sys.exit(1)
        os.makedirs(HOME, exist_ok=True)
        shutil.copyfile(src, os.path.join(HOME, "apns.p8"))
        os.chmod(os.path.join(HOME, "apns.p8"), 0o600)
        with LOCK:
            cfg = load(CONFIG, {})
            cfg["apns"] = {"key_id": sys.argv[3].strip(), "team_id": sys.argv[4].strip(),
                           "topic": "com.imosaab.mosaadi"}
            save(CONFIG, cfg)
        try:
            apns_jwt(cfg["apns"])
            print("تم ✓ التنبيهات جاهزة. افتح التطبيق في الآيفون مرة عشان يسجّل، وبعدين: python3 gateway.py push-test")
        except Exception as e:
            print("الملف ما اشتغل (تأكد إنه ملف .p8 من Apple): %s" % e)

    elif cmd == "push-test":
        data = load(USERS, {"users": []})
        total = 0
        for x in data["users"]:
            if x["role"] == "owner" and (x.get("push") or x.get("up")):
                total += send_push(x["id"], "مساعدي", "تجربة ✓ التنبيهات شغالة")
        print("وصل لـ %d جهاز." % total if total else
              "ما وصل لأي جهاز. افتح التطبيق في الآيفون (بعد التحديث) واسمح بالتنبيهات، وجرّب مرة ثانية.")

    elif cmd == "wake-setup":
        url = sys.argv[2] if len(sys.argv) > 2 else ""
        dev, mac = mac_address()
        if not mac:
            print("ما لقيت كرت شبكة متصل (en0/en1).")
            sys.exit(1)
        with LOCK:
            cfg = load(CONFIG, {})
            cfg.setdefault("wake_token", secrets.token_urlsafe(24))
            if url:
                cfg.setdefault("shared", {})["wake_url"] = url.rstrip("/")
            save(CONFIG, cfg)
        if dev != "en0":
            print("\n  ⚠️ الماك متصل واي فاي. التصحية تشتغل أضمن بالسلك.\n")
        port = urllib.parse.urlsplit(url).port or 9009 if url else 9009
        print("\n  1) على الماك (مرة وحدة):\n")
        print("      sudo pmset -a womp 1 && sudo pmset -a tcpkeepalive 1\n")
        print("  2) في الـ NAS: Container Manager ← Project ← Create، والصق هذا:\n")
        print("services:\n  mac-waker:\n    image: python:3.12-alpine\n    container_name: mac-waker")
        print("    network_mode: host\n    restart: unless-stopped\n    environment:")
        print('      MAC: "%s"\n      TOKEN: "%s"\n      PORT: "%d"' % (mac, cfg["wake_token"], port))
        print("    command:\n      - python\n      - -c\n      - |")
        for line in WAKER.splitlines():
            print("        " + line)
        print("\n  3) " + ("خلاص ✓ التطبيقات بتاخذ العنوان تلقائياً." if url else
                         "شغّل الأمر مرة ثانية مع عنوان الـ NAS: python3 gateway.py wake-setup http://<NAS>:9009"))
        print("     لما الماك ما يرد، بيطلع لك زر «صحّ الماك» في التطبيق.\n")

    elif cmd == "review":
        # حساب لمراجعة Apple: محادثة بس، ورمز يتكرر لين ينتهي (الافتراضي 14 يوم)
        arg = sys.argv[2] if len(sys.argv) > 2 else "14"
        with LOCK:
            data = load(USERS, {"users": []})
            pairs = load(PAIR, {"codes": []})
            old = [u["id"] for u in data["users"] if u.get("review")]
            data["users"] = [u for u in data["users"] if not u.get("review")]
            pairs["codes"] = [c for c in pairs["codes"] if c.get("user_id") not in old]
            if arg == "off":
                save(USERS, data); save(PAIR, pairs)
                print("انحذف حساب المراجعة ✓")
                sys.exit(0)
            days = int(arg)
            user = {
                "id": secrets.token_hex(4), "name": "Apple Review", "role": "member", "review": True,
                # Claude مسموح بحد صغير: المراجع يجرّب شاشة الموافقة وبعدها يرسل (كان يطلع له «مو مسموح لك»)
                "token_hash": "", "perms": {p: p in ("chat", "claude", "choose_model") for p in PERMS}, "models": ["*"],
                "disabled": False, "created": now(), "last_used": 0, "paired": False, "claude_limit": 30,
            }
            data["users"].append(user)
            save(USERS, data)
            code = "".join(secrets.choice("0123456789") for _ in range(6))
            pairs["codes"].append({"code": code, "role": "member", "user_id": user["id"],
                                   "expires": now() + days * 86400, "reusable": True})
            save(PAIR, pairs)
        print("\n  رمز المراجعة (يتكرر، يصلح %d يوم):\n\n      %s\n" % (days, code))
        if not shared_claude_key():
            print("  ⚠️ ما فيه مفتاح Claude مشترك في البوابة: المراجع بيطلع له خطأ لو اختار Claude.")
            print("     أضف المفتاح من التطبيق: الإعدادات ← العائلة ← مفتاح Claude.\n")
        print("  حطه في Review Notes مع عنوان البوابة. بعد الموافقة: python3 gateway.py review off\n")

    elif cmd == "pair":
        code = create_pair_code("owner")
        # الرمز في سطر لحاله وبدون مسافات: لو انطبع جنب كلام عربي، الترمنال في الجوال يقلب ترتيب الأرقام
        print("\n  رمز الربط (يصلح 10 دقايق):\n\n      %s\n" % code)
        print("  في التطبيق: الإعدادات ← البوابة ← اكتب الرمز. يصلح 10 دقايق.\n")

    elif cmd == "brief":
        # يطبع ملخص الصباح الحين (للتجربة). مع "send" يرسله تنبيه بعد.
        b = build_brief()
        print(b["title"] + "\n" + b["text"])
        if len(sys.argv) > 2 and sys.argv[2] == "send":
            save(BRIEF, b)
            n = sum(send_push(x["id"], b["title"], b["text"].replace("\n", " · ")[:180], {"brief": True})
                    for x in load(USERS, {"users": []})["users"] if x.get("push") and has(x, "servers"))
            print("انرسل لـ %d جهاز." % n)

    elif cmd == "merge":
        # يجمع حسابات المالك (لو ربطت أكثر من جهاز قبل 1.5.0) في حساب واحد
        with LOCK:
            data = load(USERS, {"users": []})
            owners = sorted([u for u in data["users"] if u["role"] == "owner" and not u.get("review")],
                            key=lambda u: u.get("created", 0))
            if len(owners) < 2:
                print("عندك حساب مالك واحد بس. ما فيه شي ينجمع.")
                sys.exit(0)
            main = owners[0]
            convs, seen = [], set()
            for u in owners:
                bpath = os.path.join(BACKUPS, re.sub(r"[^0-9a-f]", "", u["id"]) + ".json")
                if os.path.exists(bpath):
                    try:
                        for c in json.load(open(bpath)).get("conversations", []):
                            key = min((m.get("createdAt", 0) for m in c.get("messages", [])), default=0)
                            if key not in seen:
                                seen.add(key)
                                convs.append(c)
                    except ValueError:
                        pass
                if u is main:
                    continue
                main["extra_tokens"] = (main.get("extra_tokens", []) + [u["token_hash"]] + u.get("extra_tokens", []))[-10:]
                merged = mem_items(main)
                have = {i["text"] for i in merged}
                merged += [i for i in mem_items(u) if i["text"] not in have]
                set_mem(main, merged)
                main["push"] = (main.get("push", []) + [t for t in u.get("push", [])
                                                         if t["token"] not in {x["token"] for x in main.get("push", [])}])[-5:]
                main["display_name"] = main.get("display_name") or u.get("display_name", "")
                main["devices"] = (main.get("devices", []) + [{"name": u.get("device") or u["name"], "at": u.get("created", 0)}])[-10:]
                if os.path.exists(os.path.join(BACKUPS, u["id"] + ".json")):
                    os.remove(os.path.join(BACKUPS, u["id"] + ".json"))
                data["users"].remove(u)
            if convs:
                os.makedirs(BACKUPS, exist_ok=True)
                with open(os.path.join(BACKUPS, main["id"] + ".json"), "w") as f:
                    json.dump({"app": "mosaadi", "version": 1, "exported": int(time.time() * 1000),
                               "device": "gateway", "conversations": convs}, f, ensure_ascii=False)
            save(USERS, data)
        print("تم ✓ صار عندك حساب واحد لـ %d أجهزة. افتح التطبيق في كل جهاز ← الإعدادات ← النسخ والمزامنة ← زامن الحين." % len(owners))

    elif cmd == "users":
        for u in load(USERS, {"users": []})["users"]:
            last = time.strftime("%Y-%m-%d %H:%M", time.localtime(u["last_used"])) if u.get("last_used") else "—"
            state = "موقوف" if u.get("disabled") else ("مالك" if u["role"] == "owner" else "عضو")
            print("%-20s %-6s آخر استخدام: %s" % (u["name"], state, last))

    elif cmd in ("disable", "enable") and len(sys.argv) > 2:
        name = " ".join(sys.argv[2:])
        with LOCK:
            data = load(USERS, {"users": []})
            hits = [u for u in data["users"] if u["name"] == name and u["role"] != "owner"]
            for u in hits:
                u["disabled"] = cmd == "disable"
            save(USERS, data)
        print("تم" if hits else "ما لقيت عضو بهذا الاسم")

    else:
        print(__doc__)


if __name__ == "__main__":
    main()
