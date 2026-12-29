# 🧮 Imported Lean source

The source folder holds the signed release, the full project, and four later files. The signed release names 29 Lean files, and its manifest lists their fingerprints. The published manifest matches the one named in the final report byte for byte. The full project holds 81 files and includes many of the same proofs. Its DGM files describe a halted design and give no authority to act.

The four later files are LiveTurn, HPeople, MemoryPath, and MemorySync. Each comes after release R0222, so none belongs to its signed proofs. Signed release, full project, and later files stay apart so each keeps its own meaning.

| Material | Contents |
|---|---|
| [Release proof files](r0222/sources/live-release) | 29 Lean files named by the signed release |
| [Full proof project](r0222/sources/full-project) | 81 Lean files |
| [LiveTurn](r0222/sources/live-turn/LiveTurn.lean) | 1 supplemental file, written after the release |
| [Published results](r0222/published) | Theorem lists, axioms, and source hashes from the report |
| [Final report](r0222/ALLIS-FINAL-LEAN-REPORT.md) | Original December 26 report |
| [H_people proof](r0222-h-people/README.md) | 1 supplemental file with its own report and check, written after the release |
| [Memory path proof](r0227-memory-path/README.md) | 1 supplemental file with its own report and check, about release R0227 |
| [Memory sync proof](r0232-memory-sync/README.md) | 1 supplemental file with its own report and check, about release R0232 |
| [Rebuild script](r0222/reproduce.py) | Verifies hashes, rebuilds the proofs, and compares the results |
| [Signed release manifest](r0222-signed-manifest) | 32 file hashes, with the three project configuration files |

| Fingerprint | SHA-256 |
|---|---|
| Signed release manifest, rebuilt from the 32 release files | `07061f902e96edbca9f90a31786dfaf4e93ca0a6ec6afabc28a4e50c1764e549` |
| H384 source, the same as in the October adoption record | `0a18db8bd8cac6aefb4064acd5d0e27f76cdb3eadaf0feb58396cf343990c9e4` |

The owner approvals and launch archive are not published. **Controlling boundary:** `SYSTEM_PROVEN=NO`.

[Reproduction](../reproduction/README.md) · [Theorem inventory](../theorems/december-inventory.md) · [Start here](../README.md)
