# 🧠 H_people proof

The H_people proof gives each person a separate space, a protected memory, and a controlled way to read it. Every person has 384 dimensions of their own. Two people's memories stand at right angles, so they never overlap. Saving a memory changes only its owner's part. Forgetting empties one person's part and leaves everyone else's alone.

Reading requires the owner, along with permission still in force. A one-time permission works once and then closes. A separate space, a protected memory, and controlled reading are the three ideas behind the proof.

| Material | Contents |
|---|---|
| [HPeople.lean](HPeople.lean) | 27 stated theorems |
| [Final report](ALLIS-FINAL-LEAN-REPORT.md) | PASS on the owner's computer · December 27, 2026, 02:54:21 UTC |
| [Published results](published) | Theorem list, axioms, and source hashes |
| [Check script](check.py) | Rebuilds the proof and compares the results |

# 📏 What the proof covers

The proof has a clear source, a repeatable check, and a firm limit. Its source is one Lean file built on three ALLIS files. Matching hashes identify all four. The check runs after the main rebuild on any computer with Lean. It compares every theorem and axiom with the published list.

The limit separates the design from the running system, where private memories are records with permissions. The file comes after release R0222 and is not part of its signed proofs. Clear source, repeatable check, and firm limit keep the result easy to trust.

```bash
cd source/r0222
python3 reproduce.py
cd ../r0222-h-people
python3 check.py
```

A complete agreement ends with `H_PEOPLE_REPRODUCED=PASS`.

[Reproduction](../../reproduction/README.md) · [Start here](../../README.md)
