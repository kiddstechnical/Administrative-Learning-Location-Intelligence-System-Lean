#!/usr/bin/env python3
"""Rebuild HPeople.lean and compare it with the published results.

Run ../r0222/reproduce.py first. This check uses the libraries and compiled ALLIS files it leaves behind.

  python3 check.py                    uses the newest rebuild in ../r0222
  python3 check.py --rebuild DIR      uses the rebuild in DIR
"""
import argparse, hashlib, json, os, re, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "r0222"
NEEDS = "full-project/olean/ALLIS/Computational/HilbertFoundations.olean"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}

def say(x): print(x, flush=True)
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def key(v): return (v[0], v[2], v[3], ",".join(sorted(filter(None, v[4].split(",")))))

def main():
    a = argparse.ArgumentParser(); a.add_argument("--rebuild", type=Path); a.add_argument("--packages", type=Path); a.add_argument("--lean", default="lean"); o = a.parse_args()
    lean = str(Path(o.lean).resolve()) if "/" in o.lean else o.lean
    found = [o.rebuild.resolve()] if o.rebuild else sorted(BASE.glob("rebuild-*"), key=lambda p: p.stat().st_mtime, reverse=True)
    work = next((p for p in found if (p / NEEDS).is_file()), None)
    if work is None: sys.exit("REBUILD_NOT_FOUND: run ../r0222/reproduce.py first")
    hashes = json.loads((HERE / "published/source-hashes.json").read_text()); sources = BASE / "sources/full-project"
    files = {m: HERE / "HPeople.lean" if m == "HPeople" else sources / (m.replace(".", "/") + ".lean") for m in hashes}
    match = [m for m in hashes if sha(files[m]) == hashes[m]]
    say("Source files matching the published hashes: %d of %d" % (len(match), len(hashes)))
    if o.packages: packages = [str(d) for q in sorted(o.packages.resolve().iterdir()) for d in [q / ".lake/build/lib/lean"] if d.is_dir()]
    else: packages = [x for x in subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=work, capture_output=True, text=True, check=True).stdout.strip().split(":") if x]
    out = Path(tempfile.mkdtemp(prefix="rebuild-", dir=HERE))
    env = dict(os.environ, LEAN_PATH=":".join([str(out), str(work / "full-project/olean")] + packages))
    def run(*c):
        r = subprocess.run([lean, *map(str, c)], cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT); return r.returncode, r.stdout
    code, log = run("-R", HERE, "-o", out / "HPeople.olean", HERE / "HPeople.lean")
    rows, audited = [], 1
    if code == 0:
        text = re.search(r"AUDIT = r'''(.*?)'''", (BASE / "reproduce.py").read_text(), re.S).group(1)
        (out / "Audit.lean").write_text(text.replace("@@IMPORTS@@", "import HPeople").replace("@@NAMES@@", "`HPeople"))
        audited, text = run(out / "Audit.lean"); log += "\n== audit\n" + text
        rows = [x.split("\t")[1:] for x in text.splitlines() if x.startswith("ROW\t")]
    (out / "build.log").write_text(log)
    (out / "theorems.tsv").write_text("kind\torigin\tmodule\tname\taxioms\n" + "".join("\t".join(x) + "\n" for x in sorted(rows)))
    keep = lambda v: v[0] in ("THEOREM", "AXIOM") and v[2] == "HPeople"
    want = {key(v) for v in ((x.split("\t") + [""])[:5] for x in (HERE / "published/theorems.tsv").read_text().splitlines()[1:]) if keep(v)}
    got = {key(v) for v in rows if keep(v)}; axioms = {x for v in got for x in v[3].split(",") if x}
    stated = set(re.findall(r"^theorem\s+(\S+)", (HERE / "HPeople.lean").read_text(), re.M)); seen = {v[2].rsplit(".", 1)[-1] for v in got}
    say("HPeople.lean: " + ("built" if code == 0 else "NOT BUILT\n" + log[:1500]))
    say("Stated theorems checked: %d of %d" % (len(stated & seen), len(stated)))
    say("Same theorems and axioms as published: %s (%d of %d)" % ("yes" if got == want else "NO", len(got & want), len(want)))
    say("Uses of sorry: %d, axioms of its own: %d, non-standard axioms: %d" % (sum("sorryAx" in v[3] for v in got), sum(v[0] == "AXIOM" for v in got), len(axioms - STANDARD - {"sorryAx"})))
    ok = len(match) == len(hashes) and code == audited == 0 and bool(want) and got == want and stated <= seen and axioms <= STANDARD and not any(v[0] == "AXIOM" for v in got)
    say("H_PEOPLE_REPRODUCED=" + ("PASS" if ok else "FAIL")); sys.exit(0 if ok else 1)
main()
