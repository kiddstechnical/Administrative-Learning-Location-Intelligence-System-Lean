# 🔁 Memory sync proof

The memory sync proof covers agreement, deletion, and separation for the two copies of each person's memories. PostgreSQL holds the main copy, and Chroma holds the duplicate. A repair compares the two and leaves them the same. A second repair changes nothing more. A repair cut off by a power loss ends in the same place once it runs again.

A deleted memory stays deleted until its owner saves it again. One person's repair leaves everyone else's memories alone, even inside a shared collection. Agreement, deletion, and separation hold in every state the model can reach.

| Rule | Theorems |
|---|---|
| After a repair, both copies match | `copies_match` |
| Repairing twice equals repairing once | `repair_twice` · `cut_off_then_repaired` |
| A deleted memory never returns unless its owner saves it again | `delete_counts` · `deleted_never_returns` |
| One person's repair touches nobody else | `others_untouched` · `others_rows_untouched` |
| Repairs, damage, and other people never change what a person has | `kept_until_own_change` |

# 🔗 How the model relates to the programs

The model follows the live programs through single writes, random comparison, and deliberate damage. Each write to either store forms its own step, so a power cut can fall between any two. The steps include saves, deletions, outages, damaged rows, and repairs. A comparison runs the sync programs of release R0232 beside the model for 1,800 random steps, on a real PostgreSQL and a real Chroma. Both stores hold the same records as the model after every step, through 178 power cuts.

A second comparison damages the programs in 11 ways, such as removing the note about a deletion, and it detects all 11. Both comparisons run on a test computer with invented memories, never on the live system. Single writes, random comparison, and deliberate damage tie the model to the code.

# ⛔ Where the proof stops

The proof stops at three borders: outside tools, other copies, and one known gap. It assumes record names nobody else can make, sound fingerprints, and stores able to write and delete as told. It also assumes one repair at a time for each person, as the programs arrange. Backups and chat history sit outside it. The proof says nothing about whether a memory is true.

The gap needs PostgreSQL away, a second save of the same words, and a power cut between two writes. Under those conditions the memory is lost, and `second_save_cut_off_can_lose_it` records the case. Outside tools, other copies, and one known gap remain beyond the proof.

| Material | Contents |
|---|---|
| [MemorySync.lean](MemorySync.lean) | 43 stated theorems |
| [Published results](published) | Theorem list, axioms, and source hash |
| [Check script](check.py) | Rebuilds the proof and compares the results |

```bash
cd source/r0232-memory-sync
python3 check.py
```

A complete agreement ends with `MEMORY_SYNC_REPRODUCED=PASS`. The Claude assistant writes this proof, so an independent review remains outstanding.

| Release named by this proof | Identity |
|---|---|
| R0232 manifest | `b9c2b5f08f8d3d1818107be0c761ac915478aec867e46498c18b5360f2e238a5` |

[Memory path proof](../r0227-memory-path/README.md) · [Reproduction](../../reproduction/README.md) · [Start here](../../README.md)
