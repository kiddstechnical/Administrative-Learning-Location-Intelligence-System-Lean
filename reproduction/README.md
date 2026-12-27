# 🔁 Reproduction guide

The original December proof project was imported without changing its mathematical content. Every source file matches the hash recorded in the final host report of December 26, 2026. The package pins Lean 4.34.0 and one exact Mathlib commit, whose own dependency lockfile fixes the remaining libraries. The original P12C-09 disproof remains part of the imported record.

## Rebuild the proofs

The rebuild requires Linux or macOS, Python 3.9 or later, git, and [elan](https://github.com/leanprover/elan), which installs Lean. The procedure downloads several gigabytes of compiled mathematics before it examines the ALLIS files.

```bash
git clone https://github.com/kiddstechnical/Administrative-Learning-Location-Intelligence-System-Lean
cd Administrative-Learning-Location-Intelligence-System-Lean/source/r0222
python3 reproduce.py
cd ../r0222-h-people
python3 check.py
```

The script verifies each file hash, builds every proof, and records the axioms used by each result. It then compares the outcome with the published theorem list. A complete agreement ends with `REPRODUCED=PASS`. The second script checks the H_people proof and ends with `H_PEOPLE_REPRODUCED=PASS`. The same procedure is available as a [GitHub workflow](../.github/workflows/rebuild.yml), which uses a computer supplied by GitHub.

## Rebuild record

| Environment | Scope | Result |
|---|---|---|
| Owner's computer, final host report | Release 29/29 · full project 81/81 · LiveTurn 1/1 | PASS |
| Owner's computer, rebuilt from the packaged ZIP | Release 29/29 · full project 81/81 · LiveTurn 1/1 | PASS |
| Second computer, operated by the Claude assistant | Release 29/29 · full project 40/81 · LiveTurn 1/1 | PASS within this scope |
| GitHub-hosted computer, [December 26, 2026 run](https://github.com/kiddstechnical/Administrative-Learning-Location-Intelligence-System-Lean/actions/runs/52038667578) | Release 29/29 · full project 81/81 · LiveTurn 1/1 | **PASS** |
| Owner's computer, final host report with H_people | Release 29/29 · full project 81/81 · LiveTurn 1/1 · H_people 1/1 | PASS |
| GitHub-hosted computer, [run with H_people](https://github.com/kiddstechnical/Administrative-Learning-Location-Intelligence-System-Lean/actions/runs/52047642270) | Release 29/29 · full project 81/81 · LiveTurn 1/1 · H_people 1/1 | **PASS** |
| Independent reviewer | Complete package | Outstanding |

The second computer could not obtain the compiled Mathlib library, so the 41 files requiring Mathlib were not rebuilt there. The GitHub-hosted computer obtained the library and rebuilt all 112 files, with the same theorems and axioms as the published results. The Claude assistant helped prepare the package, wrote LiveTurn and the H_people proof, and configured the GitHub rebuild. These results demonstrate agreement on other computers rather than independent human review. An independent result should record the reviewer, computer, source hash, and final outcome.

## Material status

| Required material | Status |
|---|---|
| Original Lean project | Imported · [source](../source/README.md) |
| Dependency versions | Pinned · [libraries.json](../source/r0222/libraries.json) |
| Final December reports | Imported · [667 theorems](../source/r0222/ALLIS-FINAL-LEAN-REPORT.md) · [694 theorems](../source/r0222-h-people/ALLIS-FINAL-LEAN-REPORT.md) |
| Signed proof manifest | Imported · hash matches the final report |
| Declaration-level theorem inventory | Published · [694 stated theorems](../theorems/december-inventory.md) |
| Sensitive material scan | Complete · no passwords, keys, or personal file paths found in the Lean files |
| Launch archive and signed approvals | Not published |
| Independent human review | Outstanding |

[Start here](../README.md)
