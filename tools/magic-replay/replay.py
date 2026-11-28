#!/usr/bin/env python3
"""Pinned offline replay of Lean modules in this checkout against Lean 4.33.1
and the selected Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 cache closure.

  replay.py prepare DIR            (online)  release + receipt + archives into DIR
  replay.py check DIR Module...    (offline) verify DIR read-only, build in scratch,
                                             warnings as errors, then leanchecker
"""
import argparse, hashlib, os, re, shutil, subprocess, sys, tarfile, tempfile
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
RELEASE_NAME = "lean-4.33.1-linux.tar.zst"
RELEASE_URL = ("https://github.com/leanprover/lean4/releases/download/"
               "v4.33.1/" + RELEASE_NAME)
RELEASE_SIZE = 570405234
RELEASE_SHA = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
RECEIPT_SHA = "0946208ddd39a20ecff44d551ef72bfff36bd5046e2386d6f21a3b93217b9cb5"
RECEIPT_ROWS = 839
URL_RE = re.compile(r"^https://lakecache\.blob\.core\.windows\.net/"
                    r"mathlib4(-master)?/f/([0-9a-f]{16})\.ltar$")
CORE_ROOTS = {"Init", "Lean", "Std", "Lake"}


def log(msg):
    print(f"[replay] {msg}", flush=True)


def die(msg):
    print(f"[replay] FAIL: {msg}", file=sys.stderr, flush=True)
    sys.exit(1)


def sha_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_receipt(data):
    if hashlib.sha256(data).hexdigest() != RECEIPT_SHA:
        die("receipt SHA256 mismatch")
    text = data.decode("utf-8")
    if not text.endswith("\n") or "\r" in text:
        die("receipt must use LF line endings with a final LF")
    rows = text[:-1].split("\n")
    if len(rows) != RECEIPT_ROWS or rows != sorted(rows):
        die("receipt must have 839 sorted rows")
    out = []
    for r in rows:
        mod, url, size, digest = r.split("\t")
        m = URL_RE.match(url)
        if not m or not re.fullmatch(r"[0-9a-f]{64}", digest):
            die(f"bad receipt row: {r}")
        out.append((mod, url, int(size), digest, m.group(2) + ".ltar"))
    return out


def file_ok(path, size, digest):
    return path.is_file() and path.stat().st_size == size and sha_file(path) == digest


def download(url, dest, size, digest):
    if file_ok(dest, size, digest):
        return "cached"
    tmp = dest.with_name(dest.name + ".part")
    for attempt in range(3):
        try:
            with urllib.request.urlopen(url, timeout=300) as r, open(tmp, "wb") as f:
                shutil.copyfileobj(r, f, 1 << 20)
            if file_ok(tmp, size, digest):
                os.replace(tmp, dest)
                return "fetched"
            err = "size/SHA256 mismatch"
        except OSError as e:
            err = str(e)
    tmp.unlink(missing_ok=True)
    die(f"{url}: {err}")


def cmd_prepare(args):
    d = Path(args.dir).resolve()
    (d / "ltar").mkdir(parents=True, exist_ok=True)
    receipt = (HERE / "archives.tsv").read_bytes()
    rows = parse_receipt(receipt)
    log(f"release -> {d / RELEASE_NAME}")
    download(RELEASE_URL, d / RELEASE_NAME, RELEASE_SIZE, RELEASE_SHA)
    (d / "archives.tsv").write_bytes(receipt)
    with ThreadPoolExecutor(max_workers=12) as pool:
        res = list(pool.map(lambda r: download(r[1], d / "ltar" / r[4], r[2], r[3]), rows))
    log(f"archives: {res.count('fetched')} fetched, {res.count('cached')} already valid, "
        f"{sum(r[2] for r in rows)} bytes total")
    log("prepare: PASS")


def extract_release(archive, dest):
    if shutil.which("zstd"):
        subprocess.run(["tar", "--zstd", "-xf", str(archive), "-C", str(dest)], check=True)
        return
    try:
        from compression import zstd  # Python >= 3.14
        opener = zstd.open(archive, "rb")
    except ImportError:
        try:
            import zstandard
        except ImportError:
            die("need the zstd program, Python >= 3.14, or the 'zstandard' module")
        opener = zstandard.ZstdDecompressor().stream_reader(open(archive, "rb"))
    with opener as stream:
        with tarfile.open(fileobj=stream, mode="r|") as tar:
            if hasattr(tarfile, "data_filter"):
                tar.extractall(dest, filter="tar")
            else:
                tar.extractall(dest)


def module_path(mod):
    return REPO.joinpath(*mod.split(".")).with_suffix(".lean")


IMPORT_RE = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.«»']+)", re.M)


def header_imports(src):
    # imports appear before the first non-import command; strip comments roughly
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    src = re.sub(r"--[^\n]*", "", src)
    head = []
    for line in src.splitlines():
        s = line.strip()
        if not s or s in ("module", "prelude"):
            continue
        m = IMPORT_RE.match(line)
        if not m:
            break
        head.append(m.group(1))
    return head


def local_closure(mods):
    order, seen = [], {}

    def visit(m, stack):
        if seen.get(m) == "done":
            return
        if seen.get(m) == "active":
            die(f"import cycle: {' -> '.join(stack + [m])}")
        p = module_path(m)
        if not p.is_file():
            die(f"module {m} not found at {p}")
        seen[m] = "active"
        for imp in header_imports(p.read_text(encoding="utf-8")):
            if imp.split(".")[0] not in CORE_ROOTS and module_path(imp).is_file():
                visit(imp, stack + [m])
        seen[m] = "done"
        order.append(m)

    for m in mods:
        visit(m, [])
    return order


def run(cmd, env, cwd):
    log("$ " + " ".join(cmd))
    r = subprocess.run(cmd, env=env, cwd=cwd)
    if r.returncode != 0:
        die(f"exit {r.returncode}: {' '.join(cmd)}")


def cmd_check(args):
    d = Path(args.dir).resolve()
    receipt = d / "archives.tsv"
    if not receipt.is_file():
        die(f"missing {receipt}")
    rows = parse_receipt(receipt.read_bytes())
    log("receipt: 839 rows, SHA256 OK")
    rel = d / RELEASE_NAME
    if not file_ok(rel, RELEASE_SIZE, RELEASE_SHA):
        die(f"{rel}: missing or size/SHA256 mismatch")
    log("release: size and SHA256 OK")
    bad = [r[4] for r in rows if not file_ok(d / "ltar" / r[4], r[2], r[3])]
    if bad:
        die(f"{len(bad)} archive(s) missing or mismatched, first: {bad[0]}")
    log("archives: all 839 size and SHA256 OK")

    scratch = Path(args.scratch).resolve() if args.scratch else Path(tempfile.mkdtemp(prefix="magic-replay-"))
    if scratch == d or d in scratch.parents:
        die("scratch must be outside DIR (DIR is read-only input)")
    if scratch.exists() and any(scratch.iterdir()):
        die(f"scratch {scratch} must be empty")
    scratch.mkdir(parents=True, exist_ok=True)
    log(f"scratch: {scratch}")
    extract_release(rel, scratch)
    bindir = scratch / "lean-4.33.1-linux" / "bin"
    compiled = scratch / "compiled"
    compiled.mkdir()
    listing = "".join(str(d / "ltar" / r[4]) + "\n" for r in rows)
    r = subprocess.run([str(bindir / "leantar"), "-x", "-"], input=listing, text=True, cwd=compiled)
    if r.returncode != 0:
        die(f"leantar -x exited {r.returncode}")
    log("cache: 839 archives unpacked")

    build = scratch / "build"
    build.mkdir()
    libs = [build, compiled / ".lake" / "build" / "lib" / "lean"]
    pk = compiled / ".lake" / "packages"
    if pk.is_dir():
        libs += sorted(p / ".lake" / "build" / "lib" / "lean" for p in pk.iterdir()
                       if (p / ".lake" / "build" / "lib" / "lean").is_dir())
    env = {"PATH": f"{bindir}:/usr/bin:/bin", "LEAN_PATH": ":".join(map(str, libs)),
           "HOME": str(scratch), "LANG": "C.UTF-8"}
    run(["lean", "--version"], env, REPO)
    order = local_closure(args.modules)
    log("build order: " + ", ".join(order))
    for m in order:
        rel_src = module_path(m).relative_to(REPO)
        olean = build.joinpath(*m.split(".")).with_suffix(".olean")
        olean.parent.mkdir(parents=True, exist_ok=True)
        run(["lean", "-DwarningAsError=true", "-o", str(olean),
             "-i", str(olean.with_suffix(".ilean")), str(rel_src)], env, REPO)
    run(["leanchecker", "--verbose", *args.modules], env, REPO)
    if args.axioms:
        probe = scratch / "Axioms.lean"
        probe.write_text("".join(f"import {m}\n" for m in args.modules) +
                         "".join(f"#print axioms {a}\n" for a in args.axioms))
        run(["lean", str(probe)], env, scratch)
    if not args.keep_scratch and not args.scratch:
        shutil.rmtree(scratch, ignore_errors=True)
    log("check: PASS")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("prepare", help="download release, receipt and archives into DIR")
    p.add_argument("dir")
    p.set_defaults(fn=cmd_prepare)
    c = sub.add_parser("check", help="offline verify, build and leanchecker")
    c.add_argument("dir")
    c.add_argument("modules", nargs="+", metavar="Module")
    c.add_argument("--scratch", help="empty directory outside DIR (default: new temp dir)")
    c.add_argument("--keep-scratch", action="store_true")
    c.add_argument("--axioms", action="append", default=[], metavar="DECL",
                   help="also run '#print axioms DECL' (repeatable)")
    c.set_defaults(fn=cmd_check)
    a = ap.parse_args()
    a.fn(a)


if __name__ == "__main__":
    main()
