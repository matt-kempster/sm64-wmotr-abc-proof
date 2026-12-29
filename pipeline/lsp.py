#!/usr/bin/env python3
"""Ask a running coq-lsp about a proof without compiling the file.

  python3 pipeline/lsp.py goal FILE LINE            goals just before the first sentence on LINE
  python3 pipeline/lsp.py try  FILE LINE TAC...     run each TAC there on its own; show what is left
  python3 pipeline/lsp.py check FILE [LINE]         errors up to LINE (default: the whole file)
  python3 pipeline/lsp.py mem | stop

One daemon per worktree (and per SM64_LSP_ID, if set), started on demand; it quits after 30 idle minutes, or
after a request that leaves it above SM64_LSP_MAX_GB (default 6).  FILE is read
from disk each time: after an edit only the text from the edit on is rechecked.
The .vo files of what FILE imports must be built.  This proves nothing: only a
real build (pipeline/build.sh) counts.

Setup, once: opam switch create sm64-lsp ocaml-base-compiler.4.14.2 --no-switch
             opam install --switch=sm64-lsp coq.8.19.2 coq-lsp.0.2.3+8.19
(a switch of its own: in sm64-proof it would rebuild Coq and spoil every .vo)
"""
import glob, hashlib, json, os, re, signal, socket, subprocess, sys, threading, time

ROOT = os.path.realpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
OPAM = os.path.expanduser(os.environ.get("OPAMROOT", "~/.opam"))
SOCK = "/tmp/sm64-lsp-%s.sock" % hashlib.sha1((ROOT + os.environ.get("SM64_LSP_ID", "")).encode()).hexdigest()[:10]
IDLE = 1800
MAXGB = float(os.environ.get("SM64_LSP_MAX_GB", "6"))
WAIT = float(os.environ.get("SM64_LSP_TIMEOUT", "540"))


class Server:
    def __init__(self):
        env = dict(os.environ)
        # coq-lsp sits in its own switch; the libraries are the ones we build with
        env["COQLIB"] = OPAM + "/sm64-proof/lib/coq"
        env["COQCORELIB"] = OPAM + "/sm64-lsp/lib/coq-core"
        env["OCAMLPATH"] = OPAM + "/sm64-lsp/lib"
        env["PATH"] = OPAM + "/sm64-lsp/bin:" + env["PATH"]
        self.p = subprocess.Popen([OPAM + "/sm64-lsp/bin/coq-lsp"], cwd=ROOT, env=env,
                                  stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                  stderr=open(SOCK + ".log", "wb"))
        self.n, self.got, self.diag, self.docs = 0, {}, {}, {}
        self.cv = threading.Condition()
        threading.Thread(target=self.reader, daemon=True).start()
        uri = "file://" + ROOT
        self.ask("initialize", {
            "processId": os.getpid(), "rootUri": uri, "capabilities": {},
            "workspaceFolders": [{"uri": uri, "name": "sm64"}],
            "initializationOptions": {"check_only_on_request": True, "max_errors": 5000,
                                      "show_coq_info_messages": False, "send_diags_extra_data": False}})
        self.send({"method": "initialized", "params": {}})

    def send(self, m):
        b = json.dumps(dict(m, jsonrpc="2.0")).encode()
        self.p.stdin.write(b"Content-Length: %d\r\n\r\n" % len(b) + b)
        self.p.stdin.flush()

    def reader(self):
        f = self.p.stdout
        while True:
            n = None
            while True:
                l = f.readline()
                if not l:
                    with self.cv:
                        self.got["dead"] = True; self.cv.notify_all()
                    return
                if l == b"\r\n":
                    break
                if l.lower().startswith(b"content-length:"):
                    n = int(l.split(b":")[1])
            m = json.loads(f.read(n))
            with self.cv:
                if "id" in m and "method" not in m:
                    self.got[m["id"]] = m
                elif m.get("method") == "textDocument/publishDiagnostics":
                    self.diag[m["params"]["uri"]] = m["params"]["diagnostics"]
                self.cv.notify_all()

    def ask(self, method, params):
        self.n += 1
        i = self.n
        self.send({"id": i, "method": method, "params": params})
        end = time.time() + WAIT
        with self.cv:
            while i not in self.got:
                if "dead" in self.got:
                    raise RuntimeError("coq-lsp died; see %s.log" % SOCK)
                if not self.cv.wait(max(0.1, end - time.time())) and time.time() > end:
                    self.send({"method": "$/cancelRequest", "params": {"id": i}})
                    raise RuntimeError("no answer in %d s (SM64_LSP_TIMEOUT)" % WAIT)
            return self.got.pop(i)

    def sync(self, path):
        text = open(path, encoding="utf-8").read()
        uri = "file://" + path
        old = self.docs.get(uri)
        if old is None:
            for u in list(self.docs):          # one document at a time: memory
                self.send({"method": "textDocument/didClose", "params": {"textDocument": {"uri": u}}})
                del self.docs[u]
            self.docs[uri] = (1, text)
            self.send({"method": "textDocument/didOpen", "params": {"textDocument": {
                "uri": uri, "languageId": "coq", "version": 1, "text": text}}})
        elif old[1] != text:
            v = old[0] + 1
            self.docs[uri] = (v, text)
            self.send({"method": "textDocument/didChange", "params": {
                "textDocument": {"uri": uri, "version": v}, "contentChanges": [{"text": text}]}})
        return uri, text.split("\n")

    def goals(self, uri, line, col, cmd=None, mode="Prev"):
        p = {"textDocument": {"uri": uri, "version": self.docs[uri][0]},
             "position": {"line": line, "character": col}, "pp_format": "Str", "mode": mode}
        if cmd is not None:
            p["command"] = cmd
        return self.ask("proof/goals", p)

    def rss(self):
        s = open("/proc/%d/status" % self.p.pid).read()
        return int(re.search(r"VmRSS:\s+(\d+)", s)[1]) / 1e6


def brief(e):
    """An error without the hypotheses it lists first."""
    e = e if isinstance(e, str) else json.dumps(e)
    if "In environment" not in e:
        return e
    L = e.split("\n")
    k = max([i for i, l in enumerate(L) if re.match(r"\S.* :=? |\S+ : ", l) or l.startswith(" ")
             and i + 1 < len(L) and re.match(r"\S.* :", L[i + 1])] or [0])
    while k + 1 < len(L) and L[k + 1].startswith(" "):
        k += 1
    return "\n".join(L[k + 1:]) or e


def show(r):
    if "error" in r:
        return "ERROR " + brief(r["error"].get("message", str(r["error"])))
    r = r["result"] or {}
    out = []
    err = r.get("error")
    if err:
        out.append("ERROR " + brief(err))
    g = r.get("goals")
    if not g:
        return "\n".join(out + ([] if err else ["(no open proof here)"]))
    gs = g["goals"]
    more = sum(len(a) + len(b) for a, b in g.get("stack", []))
    out.append("%d goal(s)%s%s%s" % (len(gs), ", %d in other bullets" % more if more else "",
                                     ", %d shelved" % len(g["shelf"]) if g.get("shelf") else "",
                                     ", %d given up" % len(g["given_up"]) if g.get("given_up") else ""))
    for k, x in enumerate(gs):
        if k == 0:
            for h in x["hyps"]:
                out.append("  %s%s : %s" % (", ".join(h["names"]), " := %s" % h["def"] if h.get("def") else "", h["ty"]))
        out.append("  ===== %d\n  %s" % (k + 1, x["ty"]))
    return "\n".join(out)


def handle(srv, a):
    if a[0] == "mem":
        return "%.1f GB" % srv.rss()
    path = os.path.realpath(a[1])
    uri, L = srv.sync(path)
    t = time.time()
    if a[0] == "check":
        end = min(int(a[2]), len(L)) - 1 if len(a) > 2 else len(L) - 1
        r = srv.goals(uri, end, len(L[end]))
        time.sleep(0.3)
        ds = [d for d in srv.diag.get(uri, []) if d.get("severity") == 1 and d["range"]["start"]["line"] <= end]
        out = "\n".join("line %d: %s" % (d["range"]["start"]["line"] + 1, brief(d["message"])) for d in ds[:20])
        if "error" in r:
            out += "\nERROR " + r["error"]["message"]
        out = out or "no errors up to line %d" % (end + 1)
    else:
        l = int(a[2]) - 1
        c = len(L[l]) - len(L[l].lstrip())
        if a[0] == "goal":
            out = show(srv.goals(uri, l, c))
        else:
            out = "\n".join("--- %s\n%s" % (x, show(srv.goals(uri, l, c, x))) for x in a[3:])
    return "%s\n[%.1f s, %.1f GB]" % (out, time.time() - t, srv.rss())


def daemon():
    s = socket.socket(socket.AF_UNIX)
    if os.path.exists(SOCK):
        os.unlink(SOCK)
    s.bind(SOCK); os.chmod(SOCK, 0o600); s.listen(4); s.settimeout(IDLE)
    srv = Server()
    try:
        while True:
            c, _ = s.accept()
            with c:
                a = json.loads(c.makefile("r").readline())
                if a[0] == "stop":
                    c.sendall(b"stopped"); return
                try:
                    out = handle(srv, a)
                    big = srv.rss() > MAXGB
                    if big:
                        out += "\n(over %g GB: the server restarts at the next request)" % MAXGB
                except Exception as e:
                    out, big = "ERROR %s: %s" % (type(e).__name__, e), srv.p.poll() is not None or isinstance(e, RuntimeError)
                c.sendall(out.encode())
                if big:
                    return
    except socket.timeout:
        pass
    finally:
        os.unlink(SOCK); srv.p.kill()


def main():
    a = sys.argv[1:]
    if not a or a[0] not in ("goal", "try", "check", "mem", "stop", "--daemon"):
        sys.exit(__doc__)
    if a[0] == "--daemon":
        return daemon()
    if len(a) > 1:
        a[1] = os.path.realpath(a[1])
    for k in range(200):
        c = socket.socket(socket.AF_UNIX)
        try:
            c.connect(SOCK); break
        except OSError:
            if a[0] in ("mem", "stop"):
                sys.exit("no server running")
            if k == 0:
                subprocess.Popen([sys.executable, os.path.abspath(__file__), "--daemon"], cwd=ROOT,
                                 stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                                 stderr=open(SOCK + ".err", "wb"), start_new_session=True)
            time.sleep(0.1)
    else:
        sys.exit("server did not start; see %s.err" % SOCK)
    c.sendall((json.dumps(a) + "\n").encode())
    out = b"".join(iter(lambda: c.recv(65536), b"")).decode()
    print(out)
    sys.exit(out.startswith("ERROR"))


if __name__ == "__main__":
    main()
