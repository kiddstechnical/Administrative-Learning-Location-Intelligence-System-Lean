<div align="center">

# ALLIS — Lean Formal Verification

### Administrative Learning and Location Intelligence System

**Mathematical foundations, qualified results, and architectural correspondence**

<br>

![Proof source](https://img.shields.io/badge/PROOF_SOURCE-IMPORTED-22c55e?style=for-the-badge)
![Lean](https://img.shields.io/badge/LEAN-4.34.0-7c3aed?style=for-the-badge)
![October](https://img.shields.io/badge/OCTOBER-24_PRINCIPAL_CHECKS-9333ea?style=for-the-badge)
![December](https://img.shields.io/badge/DECEMBER-772_STATED_THEOREMS-22c55e?style=for-the-badge)
![System](https://img.shields.io/badge/SYSTEM_PROVEN-NO-64748b?style=for-the-badge)

**Kidd's Technical Services · ALLIS**

</div>

---

# 🧭 Begin here

This companion holds the proofs behind ALLIS, a guide for reading them, and a way to check them. The proofs are original Lean files, and Lean accepts all 772 distinct stated theorems. They describe rules about identity, permission, place, and memory. The guide begins with plain questions before it turns to formal terms. Each table leads from a subject to the exact line in a file.

The check rebuilds every proof on another computer and compares the results. A passing check covers the rules as written, while DGM stays halted and the whole system stays unproven. Proofs, a reading guide, and a repeatable check give every visitor a place to begin.

| Review path | Document |
|---|---|
| 🟪 Explore mathematical results | [Principal result index](theorems/README.md) |
| 🧾 Compare mathematical inventories | [Report inventory](reports/README.md) |
| 📚 Find an individual theorem | [December theorem inventory](theorems/december-inventory.md) |
| 🧮 Read the original Lean files | [Imported source](source/README.md) |
| 🧠 Read the H_people proof | [H_people proof](source/r0222-h-people/README.md) |
| 🔐 Read the memory path proof | [Memory path proof](source/r0227-memory-path/README.md) |
| 🔁 Read the memory sync proof | [Memory sync proof](source/r0232-memory-sync/README.md) |
| 🔁 Reproduce the original mathematics | [Reproduction guide](reproduction/README.md) |
| 🌐 Understand ALLIS | [Primary architecture repository](https://github.com/kiddstechnical/ALLIS-Administrative-Learning-and-Location-Intelligence-System) |

```mermaid
flowchart TB
    A["🧭 RESEARCH QUESTION"]:::question --> B["🟪 FORMAL DEFINITION"]:::formal
    B --> C["✅ PROOF OR COUNTEREXAMPLE"]:::result
    C --> D["🔗 ARCHITECTURAL CORRESPONDENCE"]:::boundary
    D --> E["📚 SUPPORTED CLAIM AND LIMITS"]:::question
    classDef question fill:#0ea5e9,stroke:#075985,color:#ffffff,stroke-width:2px;
    classDef formal fill:#7c3aed,stroke:#4c1d95,color:#ffffff,stroke-width:2px;
    classDef result fill:#16a34a,stroke:#166534,color:#ffffff,stroke-width:2px;
    classDef boundary fill:#f97316,stroke:#9a3412,color:#ffffff,stroke-width:2px;
```

---

# 📐 Three levels of mathematical review

Mathematical review works at three levels: plain meaning, formal statement, and complete proof. Plain meaning tells what a rule does and why it matters to a community. A general reader needs no mathematics to follow it. A formal statement names the exact conditions behind the rule. Those conditions work like the boundary lines on a map, because the rule holds only inside them.

A complete proof shows every step, and a specialist can rebuild it from the original files. No independent reviewer has rebuilt and examined the full set yet. Plain meaning, formal statement, and complete proof let each reader go as deep as they wish.

| Level | Material |
|---|---|
| 1 · General academic | Meaning, purpose, implications, and limitations |
| 2 · Technical academic | Formal statements, assumptions, and correspondence |
| 3 · Mathematical specialist | Original Lean proof bodies and rebuild procedure · independent review outstanding |

**Controlling boundary:** `SYSTEM_PROVEN=NO`.
