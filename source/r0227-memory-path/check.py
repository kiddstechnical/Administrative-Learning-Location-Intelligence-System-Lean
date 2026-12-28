#!/usr/bin/env python3
"""Rebuild MemoryPath.lean and compare it with the published results.

The file uses Lean alone, so this check needs no other library and no earlier rebuild.

  python3 check.py                 uses the lean command from elan
  python3 check.py --lean PATH     uses the lean program at PATH
"""
import argparse, hashlib, json, os, re, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "r0222"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}

def say(x): print(x, flush=True)
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def key(v): return (v[0], v[2], v[3], ",".join(sorted(filter(None, v[4].split(",")))))

def main():
    a = argparse.ArgumentParser(); a.add_argument("--lean", default="lean"); o = a.parse_args()
    lean = str(Path(o.lean).resolve()) if "/" in o.lean else o.lean
    hashes = json.loads((HERE / "published/source-hashes.json").read_text())
    match = [m for m in hashes if sha(HERE / (m + ".lean")) == hashes[m]]
    say("Source files matching the published hashes: %d of %d" % (len(match), len(hashes)))
    out = Path(tempfile.mkdtemp(prefix="rebuild-", dir=HERE))
    env = dict(os.environ, LEAN_PATH=str(out))
    def run(*c):
        r = subprocess.run([lean, *map(str, c)], cwd=HERE, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT); return r.returncode, r.stdout
    code, log = run("-R", HERE, "-o", out / "MemoryPath.olean", HERE / "MemoryPath.lean")
    rows, audited = [], 1
    if code == 0:
        text = re.search(r"AUDIT = r'''(.*?)'''", (BASE / "reproduce.py").read_text(), re.S).group(1)
        (out / "Audit.lean").write_text(text.replace("@@IMPORTS@@", "import MemoryPath").replace("@@NAMES@@", "`MemoryPath"))
        audited, text = run(out / "Audit.lean"); log += "\n== audit\n" + text
        rows = [x.split("\t")[1:] for x in text.splitlines() if x.startswith("ROW\t")]
    (out / "build.log").write_text(log)
    (out / "theorems.tsv").write_text("kind\torigin\tmodule\tname\taxioms\n" + "".join("\t".join(x) + "\n" for x in sorted(rows)))
    keep = lambda v: v[0] in ("THEOREM", "AXIOM")
    want = {key(v) for v in ((x.split("\t") + [""])[:5] for x in (HERE / "published/theorems.tsv").read_text().splitlines()[1:]) if keep(v)}
    got = {key(v) for v in rows if keep(v)}; axioms = {x for v in got for x in v[3].split(",") if x}
    stated = set(re.findall(r"^theorem\s+(\S+)", (HERE / "MemoryPath.lean").read_text(), re.M)); seen = {v[2].rsplit(".", 1)[-1] for v in got}
    say("MemoryPath.lean: " + ("built" if code == 0 else "NOT BUILT\n" + log[:1500]))
    say("Stated theorems checked: %d of %d" % (len(stated & seen), len(stated)))
    say("Same theorems and axioms as published: %s (%d of %d)" % ("yes" if got == want else "NO", len(got & want), len(want)))
    say("Uses of sorry: %d, axioms of its own: %d, non-standard axioms: %d" % (sum("sorryAx" in v[3] for v in got), sum(v[0] == "AXIOM" for v in got), len(axioms - STANDARD - {"sorryAx"})))
    ok = len(match) == len(hashes) and code == audited == 0 and bool(want) and got == want and stated <= seen and axioms <= STANDARD and not any(v[0] == "AXIOM" for v in got)
    say("MEMORY_PATH_REPRODUCED=" + ("PASS" if ok else "FAIL")); sys.exit(0 if ok else 1)
main()
