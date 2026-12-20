"""Run the PSS calculator with the local JP replay engine, or search a saved job."""
import argparse
import json
import sys
import time
from http.server import BaseHTTPRequestHandler, HTTPServer
from pathlib import Path

DOCS=Path(__file__).resolve().parent
ROOT=DOCS.parents[3]
OUT=ROOT/"build/pss-tyler"
sys.path.insert(0,str(DOCS.parent/"instrumentation/fast-reset"))
from controller_cases import cases
from transition_routes import studies as study_catalog
from controller_search import search, settings

DEFAULT_MOVIE=OUT/"hsg/private-cases/exact-incoming-room.m64"


def compact(data):
    return json.dumps(data,allow_nan=False,separators=(",",":")).encode("utf8")


def run(movie,q):
    for event in search(movie,q):
        if event["type"]=="result":
            return event


def demos(movie,studies=False):
    data={}
    catalog=study_catalog() if studies else cases()
    for name,case in catalog.items():
        print(name,flush=True)
        data[name]=run(movie,case["query"])
    OUT.mkdir(exist_ok=True,parents=True)
    output="controller-studies.json" if studies else "controller-demos.json"
    (OUT/output).write_bytes(compact(data))


class Calculator(BaseHTTPRequestHandler):
    """Only serve the generated page, its CSV and fixed-format searches."""
    timeout=10
    def finish(self):
        self.server.active=time.monotonic()
        super().finish()

    def valid(self):
        return self.headers.get("Host")==self.server.host

    def respond(self,media,body=None):
        self.send_response(200)
        self.send_header("Content-Type",media)
        self.send_header("Cache-Control","no-store")
        self.send_header("Connection","close")
        if body is not None:
            self.send_header("Content-Length",str(len(body)))
        self.end_headers()
        if body is not None:
            self.wfile.write(body)

    def do_GET(self):
        if not self.valid():
            return self.send_error(400)
        if self.path in ("/","/wall-orders.html"):
            page=(OUT/"wall-orders.html").read_bytes()
            self.respond("text/html; charset=utf-8",page.replace(b"const jpLive=false;",b"const jpLive=true;"))
        elif self.path in ("/wall-ranges/index.html", "/wall-ranges/walls.csv",
                           "/wall-ranges/transitions.csv"):
            path = OUT / self.path[1:]
            if not path.is_file():
                return self.send_error(404)
            media = "text/html" if path.suffix == ".html" else "text/csv"
            self.respond(media + "; charset=utf-8", path.read_bytes())
        elif self.path=="/wall-caps.csv":
            self.respond("text/csv",(OUT/"wall-caps.csv").read_bytes())
        else:
            self.send_error(404)

    def do_POST(self):
        if not (self.valid() and self.path=="/search" and
                self.headers.get("Origin")=="http://"+self.server.host and
                self.headers.get_content_type()=="application/json"):
            return self.send_error(403)
        try:
            length=int(self.headers.get("Content-Length",0))
            if not 1<=length<=32768:
                raise ValueError
            job=json.loads(self.rfile.read(length))
            settings(job)
        except (ValueError,TypeError,RecursionError) as ex:
            self.respond("application/x-ndjson",compact(dict(type="error",error=str(ex) or "Invalid search.")))
            return
        self.respond("application/x-ndjson")
        try:
            for event in search(self.server.movie,job):
                self.wfile.write(compact(event)+b"\n")
                self.wfile.flush()
        except (ConnectionError,TimeoutError):
            return  # Client cancelled or left the page.
        except Exception as ex:
            print("Replay stopped:",repr(ex),file=sys.stderr,flush=True)
            self.wfile.write(compact(dict(type="error",error="JP replay stopped. See the local runner output.")))


def serve(movie,port,idle):
    if not (OUT/"wall-orders.html").exists():
        raise SystemExit("Generate wall-orders.html first.")
    with HTTPServer(("127.0.0.1",port),Calculator) as server:
        server.movie=movie
        server.host="127.0.0.1:"+str(server.server_port)
        print("Live JP replay at http://"+server.host+"/",flush=True)
        print("Ctrl+C stops the runner. Idle timeout in minutes:",idle,flush=True)
        server.timeout=1
        server.active=time.monotonic()
        while time.monotonic()-server.active<60*idle:
            server.handle_request()


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--movie",type=Path,default=DEFAULT_MOVIE)
    parser.add_argument("--port",type=int,default=8741)
    parser.add_argument("--idle",type=int,default=60,help="Stop after this many idle minutes.")
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument("--demos",action="store_true",help="Record the optional offline example traces.")
    mode.add_argument("--studies",action="store_true",help="Run the longer example searches and save the outcomes.")
    mode.add_argument("--job",type=Path,help="Read an exported search JSON and write results to standard output.")
    args=parser.parse_args()
    if not args.movie.is_file():
        raise SystemExit("Missing local opening movie: "+str(args.movie))
    if args.studies:
        demos(args.movie,True)
    elif args.demos:
        demos(args.movie)
    elif args.job:
        job=json.loads(args.job.read_text(encoding="utf-8-sig"))
        print(compact(run(args.movie,job)).decode("ascii"))
    else:
        try:
            serve(args.movie,args.port,args.idle)
        except KeyboardInterrupt:
            pass
