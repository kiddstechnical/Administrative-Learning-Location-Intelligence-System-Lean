#!/usr/bin/env python3
"""Rebuild the ALLIS R0222 Lean proofs from the sources in this folder and compare with the published results.

  python3 reproduce.py                    downloads Mathlib at the pinned commit (needs elan, git and internet)
  python3 reproduce.py --packages DIR     uses already compiled Lean packages in DIR instead

It writes only to a new folder named rebuild-..., next to this file.
"""
import argparse, hashlib, json, os, re, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
VERSION = "4.34.0"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
AUDIT = r'''import Lean
@@IMPORTS@@
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mine : List Name := [@@NAMES@@]
  for (n, ci) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    unless mine.contains m do continue
    let kind := match ci with
      | .thmInfo _ => "THEOREM"
      | .axiomInfo _ => "AXIOM"
      | _ => "OTHER"
    let axs ← liftCoreM (collectAxioms n)
    let auto := if n.isInternalDetail then "AUTO" else "USER"
    IO.println s!"ROW\t{kind}\t{auto}\t{m}\t{n}\t{String.intercalate "," (axs.toList.map toString)}"
'''

def say(x): print(x, flush=True)
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()

def check_files():
    bad = []; listed = set()
    for line in (HERE / "SHA256SUMS").read_text().splitlines():
        h, name = line.split("  ", 1); listed.add(name); p = HERE / name
        if not p.is_file() or sha(p) != h: bad.append(name)
    extra = [str(p.relative_to(HERE)) for p in (HERE / "sources").rglob("*") if p.is_file() and str(p.relative_to(HERE)) not in listed]
    for n in bad + extra: say("  CHANGED OR UNLISTED FILE: " + n)
    say("  files matching SHA256SUMS: %d of %d" % (len(listed) - len(bad), len(listed))); return not bad and not extra

def local_packages(base):
    out = []
    for q in sorted(base.iterdir()):
        for d in (q / ".lake/build/lib/lean", q / ".lake/build/lib"):
            if d.is_dir() and any(d.rglob("*.olean")): out.append(str(d)); break
    return out

def download_packages(work):
    pin = json.loads((HERE / "libraries.json").read_text())["mathlib_commit"]
    (work / "lean-toolchain").write_text("leanprover/lean4:v%s\n" % VERSION)
    (work / "lakefile.toml").write_text('name = "allisReproduction"\n\n[[require]]\nname = "mathlib"\ngit = "https://github.com/leanprover-community/mathlib4.git"\nrev = "%s"\n' % pin)
    env = dict(os.environ, MATHLIB_NO_CACHE_ON_UPDATE="1")
    for c in (["lake", "update"], ["lake", "exe", "cache", "get"]):
        say("  running: " + " ".join(c)); subprocess.run(c, cwd=work, env=env, check=True)
    r = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=work, capture_output=True, text=True, check=True)
    return [x for x in r.stdout.strip().split(":") if x]

def imports(p):
    return re.findall(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([^\s]+)", re.sub(r"/-.*?-/", "", p.read_text(), flags=re.S), flags=re.M)

def rebuild(tag, lean, work, packages):
    src = HERE / "sources" / tag; base = work / tag; out = base / "olean"; out.mkdir(parents=True)
    files = {".".join(p.relative_to(src).with_suffix("").parts): p for p in sorted(src.rglob("*.lean"))}
    env = dict(os.environ, LEAN_PATH=":".join([str(out)] + packages)); order, state, failed, log = [], {}, set(), []
    def visit(m):
        if state.get(m) == 2: return
        if state.get(m) == 1: raise RuntimeError("IMPORT_CYCLE:" + m)
        state[m] = 1
        for i in imports(files[m]):
            if i in files: visit(i)
        state[m] = 2; order.append(m)
    for m in files: visit(m)
    say("\n%s (%d files)" % (tag, len(order)))
    for n, m in enumerate(order, 1):
        rel = files[m].relative_to(src)
        if any(i in failed for i in imports(files[m])): failed.add(m)
        else:
            t = (out / rel).with_suffix(".olean"); t.parent.mkdir(parents=True, exist_ok=True)
            r = subprocess.run([lean, "-R", str(src), "-o", str(t), str(files[m])], cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            log.append("== %s (exit %d)\n%s" % (m, r.returncode, r.stdout))
            if r.returncode: failed.add(m)
        if m in failed: say("  FAIL " + m)
        elif n % 10 == 0 or n == len(order): say("  [%d/%d]" % (n, len(order)))
    def q(m): return "`" + ".".join(x if x.startswith("«") or re.fullmatch(r"[^\W\d]\w*", x) else "«" + x + "»" for x in m.split("."))
    good = [m for m in order if m not in failed]; rows, audited = [], False
    if good:
        a = base / "Audit.lean"; a.write_text(AUDIT.replace("@@IMPORTS@@", "\n".join("import " + q(m)[1:] for m in good)).replace("@@NAMES@@", ", ".join(map(q, good))))
        r = subprocess.run([lean, str(a)], cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT); audited = r.returncode == 0
        rows = [x.split("\t")[1:] for x in r.stdout.splitlines() if x.startswith("ROW\t")]
        log.append("== audit (exit %d)\n" % r.returncode + "\n".join(x for x in r.stdout.splitlines() if not x.startswith("ROW\t")))
    (base / "build.log").write_text("\n".join(log))
    (base / "theorems.tsv").write_text("kind\torigin\tmodule\tname\taxioms\n" + "".join("\t".join(x) + "\n" for x in sorted(rows)))
    def key(v): return (v[0], v[2], v[3], ",".join(sorted(filter(None, v[4].split(",")))))
    want = {key((x.split("\t") + [""])[:5]) for x in (HERE / "published" / tag / "theorems.tsv").read_text().splitlines()[1:] if x.startswith(("THEOREM", "AXIOM"))}
    got = {key(v) for v in rows if v[0] in ("THEOREM", "AXIOM")}
    axioms = {a for v in got for a in v[3].split(",") if a}; own = [v for v in got if v[0] == "AXIOM"]
    same = got == want; ok = not failed and audited and same and not own and axioms <= STANDARD
    say("  files built: %d of %d" % (len(good), len(order))); say("  same theorems and axioms as published: %s (%d of %d)" % ("yes" if same else "NO", len(got & want), len(want)))
    say("  uses of sorry: %d, axioms of its own: %d, non-standard axioms: %d" % (sum("sorryAx" in v[3].split(",") for v in got), len(own), len(axioms - STANDARD - {"sorryAx"}))); say("  " + ("PASS" if ok else "FAIL")); return ok

def main():
    a = argparse.ArgumentParser(); a.add_argument("--packages", type=Path); a.add_argument("--lean", default="lean"); o = a.parse_args()
    lean = str(Path(o.lean).resolve()) if "/" in o.lean else o.lean
    say("Checking the files in this package"); good = check_files()
    work = Path(tempfile.mkdtemp(prefix="rebuild-", dir=HERE)); (work / "lean-toolchain").write_text("leanprover/lean4:v%s\n" % VERSION)
    packages = local_packages(o.packages.resolve()) if o.packages else download_packages(work)
    v = subprocess.run([lean, "--version"], cwd=work, capture_output=True, text=True).stdout.strip(); say("  " + v)
    if "version " + VERSION + "," not in v: sys.exit("WRONG_LEAN_VERSION, this package needs " + VERSION)
    tags = json.loads((HERE / "libraries.json").read_text())["sets"]
    results = [rebuild(t, lean, work, packages) for t in tags]
    ok = good and bool(results) and all(results)
    say("\nREPRODUCED=" + ("PASS" if ok else "FAIL")); say("LOGS=" + str(work)); sys.exit(0 if ok else 1)
main()
