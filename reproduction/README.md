# 🔁 Reproduction guide

A rebuild confirms the files, the proofs, and the published results. Each source file has a fingerprint, and a changed file fails the check. The package also fixes the versions of Lean and its mathematics library. Lean then reads every proof from the beginning and rejects any gap. The disproof of P12C-09 stays in the set beside the proven rules.

The last step compares each theorem and axiom with the published list. One difference is enough to fail the rebuild. Files, proofs, and results must all agree before the rebuild passes.

## Rebuild the proofs

Rebuilding the proofs takes a suitable computer, four scripts, and some patience. The computer runs Linux or macOS with Python 3.9 or later and git. It also needs [elan](https://github.com/leanprover/elan), a small tool for installing Lean. The scripts check the main project, the H_people proof, the memory path proof, and the memory sync proof in turn. They end with `REPRODUCED=PASS`, `H_PEOPLE_REPRODUCED=PASS`, `MEMORY_PATH_REPRODUCED=PASS`, and `MEMORY_SYNC_REPRODUCED=PASS`.

The first run downloads several gigabytes of compiled mathematics. A [GitHub workflow](../.github/workflows/rebuild.yml) performs the same steps on a computer supplied by GitHub. A suitable computer, four scripts, and patience are all a reader needs.

```bash
git clone https://github.com/kiddstechnical/Administrative-Learning-Location-Intelligence-System-Lean
cd Administrative-Learning-Location-Intelligence-System-Lean/source/r0222
python3 reproduce.py
cd ../r0222-h-people
python3 check.py
cd ../r0227-memory-path
python3 check.py
cd ../r0232-memory-sync
python3 check.py
```

## Rebuild record

| Environment | Scope | Result |
|---|---|---|
| Owner's computer, final host report | Release 29/29 · full project 81/81 · LiveTurn 1/1 | PASS |
| Owner's computer, rebuilt from the packaged ZIP | Release 29/29 · full project 81/81 · LiveTurn 1/1 | PASS |
| Second computer, operated by the Claude assistant | Release 29/29 · full project 40/81 · LiveTurn 1/1 | PASS within this scope |
| GitHub-hosted computer, [December 26, 2026 run](https://github.com/kiddstechnical/Administrative-Learning-Location-Intelligence-System-Lean/actions/runs/52038667578) | Release 29/29 · full project 81/81 · LiveTurn 1/1 | **PASS** |
| Owner's computer, final host report with H_people | Release 29/29 · full project 81/81 · LiveTurn 1/1 · H_people 1/1 | PASS |
| GitHub-hosted computer, [run with H_people](https://github.com/kiddstechnical/Administrative-Learning-Location-Intelligence-System-Lean/actions/runs/52047642270) | Release 29/29 · full project 81/81 · LiveTurn 1/1 · H_people 1/1 | **PASS** |
| GitHub-hosted computer, [run with the memory path](https://github.com/kiddstechnical/Administrative-Learning-Location-Intelligence-System-Lean/actions/runs/52303900054) | Release 29/29 · full project 81/81 · LiveTurn 1/1 · H_people 1/1 · memory path 1/1 | **PASS** |
| Second computer, operated by the Claude assistant | Memory path 1/1 · memory sync 1/1 | PASS within this scope |
| Owner's computer, December 29, 2026 | Memory sync 1/1 | PASS |
| GitHub-hosted computer, [run with the memory sync](https://github.com/kiddstechnical/Administrative-Learning-Location-Intelligence-System-Lean/actions/runs/52575903147) | Release 29/29 · full project 81/81 · LiveTurn 1/1 · H_people 1/1 · memory path 1/1 · memory sync 1/1 | **PASS** |
| Independent reviewer | Complete package | Outstanding |

The rebuild record shows full agreement on two computers, partial agreement on a third, and one missing review. The owner's computer rebuilds 113 files, and a GitHub computer rebuilds all 114. Both report the same theorems and axioms. The third computer rebuilds 70 of the main 111 files because it lacks the Mathlib library. The other 41 files need the library.

The missing review calls for a person outside the project to record a name, a computer, a source fingerprint, and a result. The Claude assistant helps prepare the package and writes LiveTurn, the H_people proof, the memory path proof, and the memory sync proof, so its checks are not independent. Full agreement, partial agreement, and one missing review describe the record honestly.

## Material status

| Required material | Status |
|---|---|
| Original Lean project | Imported · [source](../source/README.md) |
| Dependency versions | Pinned · [libraries.json](../source/r0222/libraries.json) |
| Final December reports | Imported · [667 theorems](../source/r0222/ALLIS-FINAL-LEAN-REPORT.md) · [694 theorems](../source/r0222-h-people/ALLIS-FINAL-LEAN-REPORT.md) |
| Signed proof manifest | Imported · hash matches the final report |
| Declaration-level theorem inventory | Published · [772 stated theorems](../theorems/december-inventory.md) |
| Sensitive material scan | Complete · no passwords, keys, or personal file paths found in the Lean files |
| Launch archive and signed approvals | Not published |
| Independent human review | Outstanding |

[Start here](../README.md)
