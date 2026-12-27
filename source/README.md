# 🧮 Imported Lean source

This directory preserves the original Lean files behind the December 26, 2026 host report. The files remain unchanged, and their hashes agree with the published source lists. The release and full project overlap because the wider project contains many of the signed release files. Their theorem counts therefore cannot be added together.

| Material | Contents |
|---|---|
| [Release proof files](r0222/sources/live-release) | 29 Lean files named by the signed release |
| [Full proof project](r0222/sources/full-project) | 81 Lean files |
| [LiveTurn](r0222/sources/live-turn/LiveTurn.lean) | 1 supplemental file, written after the release |
| [Published results](r0222/published) | Theorem lists, axioms, and source hashes from the report |
| [Final report](r0222/ALLIS-FINAL-LEAN-REPORT.md) | Original December 26 report |
| [H_people proof](r0222-h-people/README.md) | 1 supplemental file with its own report and check, written after the release |
| [Rebuild script](r0222/reproduce.py) | Verifies hashes, rebuilds the proofs, and compares the results |
| [Signed release manifest](r0222-signed-manifest) | 32 file hashes, with the three project configuration files |

The signed manifest was reconstructed from the 32 release files rather than copied from the operating computer. Its SHA-256 is `07061f902e96edbca9f90a31786dfaf4e93ca0a6ec6afabc28a4e50c1764e549`, which equals the formal manifest hash in the final report. The equal hash shows the two files match byte for byte. The separate owner approvals and launch archive are not included.

The adopted H384 source has the SHA-256 `0a18db8bd8cac6aefb4064acd5d0e27f76cdb3eadaf0feb58396cf343990c9e4`, which agrees with the October adoption record. The H_people proof has its own folder because it comes after the signed release. DGM proof files describe a halted subsystem and grant no operating authority. `SYSTEM_PROVEN=NO` remains the controlling boundary.

[Reproduction](../reproduction/README.md) · [Theorem inventory](../theorems/december-inventory.md) · [Start here](../README.md)
