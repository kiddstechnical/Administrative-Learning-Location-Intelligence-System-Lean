<div align="center">

# ALLIS — Lean Formal Verification

### Administrative Learning and Location Intelligence System

**Mathematical foundations, qualified results, and architectural correspondence**

<br>

![Proof source](https://img.shields.io/badge/PROOF_SOURCE-IMPORTED-22c55e?style=for-the-badge)
![Lean](https://img.shields.io/badge/LEAN-4.34.0-7c3aed?style=for-the-badge)
![October](https://img.shields.io/badge/OCTOBER-24_PRINCIPAL_CHECKS-9333ea?style=for-the-badge)
![December](https://img.shields.io/badge/DECEMBER-694_STATED_THEOREMS-22c55e?style=for-the-badge)
![System](https://img.shields.io/badge/SYSTEM_PROVEN-NO-64748b?style=for-the-badge)

**Kidd's Technical Services · ALLIS**

</div>

---

# 🧭 Begin here

This companion organizes the mathematical evidence for ALLIS by research question and theorem family. Its explanations begin with the purpose of each relationship before introducing specialized mathematical terminology. The primary architecture repository retains its geographic, administrative, and computational focus. The companion holds the original Lean project beside its reading guide, evidence index, and rebuild instructions.

The October report records 24 principal checks across three workstreams, including one formal disproof. The December 26 host report records 694 distinct stated theorems and 1,226 checks including generated facts, with the H_people proof included. These overlapping inventories describe different scopes and cannot be added together. DGM is halted in the final release, and whole-system proof remains unclaimed.

| Review path | Document |
|---|---|
| 🟪 Explore mathematical results | [Principal result index](theorems/README.md) |
| 🧾 Compare mathematical inventories | [Report inventory](reports/README.md) |
| 📚 Find an individual theorem | [December theorem inventory](theorems/december-inventory.md) |
| 🧮 Read the original Lean files | [Imported source](source/README.md) |
| 🧠 Read the H_people proof | [H_people proof](source/r0222-h-people/README.md) |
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

A geographic relationship requires defined spatial conditions before its application to a particular place. Formal mathematics follows a similar discipline through definitions, assumptions, and logical conclusions. A proof establishes a relationship within its stated model, rather than universal correctness across all environments. Source and runtime correspondence provide separate evidence about an operating system.

General readers can begin with the meaning and administrative significance of each result. Technical readers can examine its statement and assumptions through the original theorem registries. Mathematical specialists can examine the original Lean declarations, dependency versions, and rebuild procedure in this repository. A complete rebuild by an independent reviewer remains outstanding.

| Level | Material |
|---|---|
| 1 · General academic | Meaning, purpose, implications, and limitations |
| 2 · Technical academic | Formal statements, assumptions, and correspondence |
| 3 · Mathematical specialist | Original Lean proof bodies and rebuild procedure · independent review outstanding |

**Controlling boundary:** `SYSTEM_PROVEN=NO`.
