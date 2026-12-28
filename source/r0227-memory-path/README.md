# 🔐 Memory path proof

The memory path proof covers ownership, consent, and removal for the memories people keep in ALLIS. Every record given to the models belongs to the person who asks the question. Each saved question carries its author's name and nobody else's. Consent takes the form of a signature over one question and one exact list of records. One signature serves one question, one time.

Removal lasts until the owner sends or writes the same words again. An answer built on a removed record stays inside ALLIS. Ownership, consent, and removal hold in every state the model can reach.

| Rule | Theorems |
|---|---|
| Only the signed-in person's own memories reach the models | `models_get_only_own_memories` · `approval_needs_own_session` · `lane_is_own` |
| No memory moves without the person's own signature, one use each | `models_get_only_signed_memories` · `one_use_each` · `answer_leaves_only_if_still_allowed` |
| Memories off means no approval, no answer from memory, and no new question accepted for saving | `turning_off_works` · `off_means_off` |
| A question is saved only for its author | `typed_by_signed_in_person` · `saved_only_for_its_author` |
| A deleted memory does not come back by itself | `delete_works` · `delete_all_works` · `delete_leaves_others` · `gone_stays_gone` · `deleted_is_not_used` |

# 🔗 How the model relates to the programs

The model follows the live programs through small steps, random comparison, and deliberate damage. Each check and each later action form two separate steps, so other people can act between them. The steps include sign-out, expired permissions, changed keys, and restarts. A comparison runs the memory programs of release R0227 beside the model for 50,000 random steps. Both sides give the same decision and hold the same records at every step.

A second comparison damages the programs in 11 ways, such as removing the signature check, and it detects all 11. A stand-in replaces the memory database in both comparisons, and neither one runs on the owner's computer. Small steps, random comparison, and deliberate damage tie the model to the code.

# ⛔ Where the proof stops

The proof stops at three borders: outside tools, model behavior, and one brief moment in saving. It assumes sound signatures, unique random numbers, and a correct sign-in service. It also assumes a database able to store and delete as told. The proof says nothing about whether an answer is true or well written. It covers the memory path and not every copy of a question in chat history.

A question already past its check can still be saved in the instant after a person turns memories off, and `prompt_on_its_way_can_land` records this case. The comparison programs stay private along with the source code of ALLIS. Outside tools, model behavior, and one brief moment in saving remain beyond the proof.

| Material | Contents |
|---|---|
| [MemoryPath.lean](MemoryPath.lean) | 35 stated theorems |
| [Published results](published) | Theorem list, axioms, and source hash |
| [Check script](check.py) | Rebuilds the proof and compares the results |

```bash
cd source/r0227-memory-path
python3 check.py
```

A complete agreement ends with `MEMORY_PATH_REPRODUCED=PASS`. The Claude assistant writes this proof, so an independent review remains outstanding.

| Release named by this proof | Identity |
|---|---|
| R0227 manifest | `6b90d69a08facf502080d156137611a2f05ce21beefbd2aa59bf67a95995a244` |

[H_people proof](../r0222-h-people/README.md) · [Reproduction](../../reproduction/README.md) · [Start here](../../README.md)
