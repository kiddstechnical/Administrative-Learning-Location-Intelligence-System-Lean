# ALLIS R0222 Lean proof sources

This package holds the original Lean files behind the ALLIS final Lean report for release R0222, so that someone else can rebuild every proof and compare the results.

## Rebuild it

You need Linux or macOS, Python 3.9 or later, git, and elan, the Lean installer (https://github.com/leanprover/elan). Then run:

    python3 reproduce.py

It downloads Lean 4.34.0 and Mathlib at commit `5ed2965256430c3649e86755f9576b54eca72435`, which takes several GB of disk space. It then builds every file, asks Lean which axioms each theorem uses, and compares the list with the published one. Success ends with `REPRODUCED=PASS`.

If you already have compiled Lean 4.34.0 packages, use `python3 reproduce.py --packages DIR`.

## What is here

- `sources/live-release/`: the proof files named by the signed live release (29 files)
- `sources/full-project/`: the full ALLIS proof project (81 files)
- `sources/live-turn/`: how one question is answered in the live release (1 files)
- `published/`: the theorem list, axioms and source hashes from the original report
- `ALLIS-FINAL-LEAN-REPORT.md`: that report
- `libraries.json`: the Lean and library versions
- `SHA256SUMS`: the hash of every file

## What a successful rebuild shows

It shows that Lean accepts these files and that they give the same theorems, resting on the same axioms, as the report. The proofs are about the rules as written in Lean. They do not show that the running programs follow those rules, that the recorded facts used as inputs are true, that ALLIS's answers are true, or that the system is secure.

LiveTurn was written after the release was built, outside its signed proof files.

The owner packed these files and test-built this package on her own computer. That is not an independent reproduction. An independent one is run by someone else on another computer.
