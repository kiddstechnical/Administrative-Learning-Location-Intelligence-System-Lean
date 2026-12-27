# ALLIS final Lean report, release R0222

- Generated: 2026-12-27T02:54:21+00:00
- **Proofs: PASS**
- **Live release checks: PASS**
- Theorems stated in the proof files and checked: 694
- With the small helper facts Lean makes itself: 1226
- Uses of `sorry`: 0
- Axioms declared by ALLIS: 0
- Results using non-standard axioms: 0
- Lean: Lean (version 4.34.0, x86_64-unknown-linux-gnu, commit 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b, Release)

## The live release this report belongs to

- descriptor sha256: `83084eefd56d9a304f493fad5feccfe0f7a11f0f9ea6cce7067241507aeb04fc`
- runtime manifest sha256: `aafa7e87e02ff8b594509d241269ae788f5e8f06ad535a34830d5bdde807c016`
- formal manifest sha256: `07061f902e96edbca9f90a31786dfaf4e93ca0a6ec6afabc28a4e50c1764e549`
- signed approval sha256: `582ea8292450d5a2b840c41409fdbc7fe6952d08ba9d53326691aa4074c38994`
- installed program files: `607`
- test completed at: `2026-12-26T22:11:24.875Z`
- answer times in its three-question test: 2 min 17 s, 2 min 20 s, 2 min 04 s

Checked on the running system:

- The release record names the installed programs: yes
- Every installed program file matches the release: yes
- All nine parts are running: yes
- The permanent start is recorded and not revoked: yes
- Both owner approvals verify for this exact release: yes
- The three-question test of this release passed and stopped cleanly: yes
- Both model copies run with no network and read-only models: yes
- Programs behind the new proofs recorded: yes

The owner holds both approval roles. This is an owner approval, not an independent review.

## The proof files named by the live release

- Result: **PASS**
- Files rebuilt from source: 29 of 29
- Theorems stated and checked: 47 (134 with Lean's own helper facts)
- Source list SHA-256: `56804ec6d790e7f269f85d62d2c70bb8c431e3b4ef31bb856520179d8ca21d48`
- Axioms used: none (114), propext (20)

- ALLIS.AuthorizedAdoption.Types: PASS
- ALLIS.AuthorizedAdoption.CryptographicInterfaces: PASS
- ALLIS.AuthorizedAdoption.AuthorizationPredicates: PASS
- ALLIS.AuthorizedAdoption.AuthorizationPredicateChecks: PASS
- ALLIS.AuthorizedAdoption.StateAndReceiptSemantics: PASS
- ALLIS.AuthorizedAdoption.StateAndReceiptChecks: PASS
- ALLIS.AuthorizedAdoption.AuthorizedApplicationSemantics: PASS
- ALLIS.AuthorizedAdoption.Bootstrap: PASS
- ALLIS.AuthorizedAdoption.T12DA: PASS
- ALLIS.AuthorizedAdoption.NBBAndPublicationSemantics: PASS
- ALLIS.AuthorizedAdoption.T12DB: PASS
- ALLIS.AuthorizedAdoption.WorkerClaimSemantics: PASS
- ALLIS.AuthorizedAdoption.T12DC: PASS
- ALLIS.AuthorizedAdoption.TerminalizationSemantics: PASS
- ALLIS.AuthorizedAdoption.P12C09: PASS
- ALLIS.ConversationalAdmission.Types: PASS
- ALLIS.ConversationalAdmission.Semantics: PASS
- ALLIS.ConversationalAdmission.TChatA: PASS
- ALLIS.ConversationalAdmission.TChatB: PASS
- ALLIS.ConversationalAdmission.TChatC: PASS
- ALLIS.ConversationalAdmission.TChatD: PASS
- ALLIS.ConversationalAdmission.TChatE: PASS
- ALLIS.ConversationalAdmission.TChatF: PASS
- ALLIS.ConversationalAdmission: PASS
- ALLIS: PASS
- IntegratedQualification: PASS
- R0209StandingRelease: PASS
- checks.ConversationalAdmissionAxiomQualification: PASS
- checks.Step12FinalQualificationR2: PASS

## The full ALLIS proof project

- Result: **PASS**
- Files rebuilt from source: 81 of 81
- Theorems stated and checked: 647 (1146 with Lean's own helper facts)
- Source list SHA-256: `7634dbf4573a73ee82d93e14052501e7f37822f8d70a7ca03161c22e862b3ae4`
- Axioms used: none (471), propext (430), propext,Classical.choice,Quot.sound (199), propext,Quot.sound (44), Quot.sound (2)

- ALLIS.AuthorizedAdoption.Types: PASS
- ALLIS.AuthorizedAdoption.CryptographicInterfaces: PASS
- ALLIS.AuthorizedAdoption.AuthorizationPredicates: PASS
- ALLIS.AuthorizedAdoption.AuthorizationPredicateChecks: PASS
- ALLIS.AuthorizedAdoption.StateAndReceiptSemantics: PASS
- ALLIS.AuthorizedAdoption.StateAndReceiptChecks: PASS
- ALLIS.AuthorizedAdoption.AuthorizedApplicationSemantics: PASS
- ALLIS.AuthorizedAdoption.Bootstrap: PASS
- ALLIS.AuthorizedAdoption.T12DA: PASS
- ALLIS.AuthorizedAdoption.NBBAndPublicationSemantics: PASS
- ALLIS.AuthorizedAdoption.T12DB: PASS
- ALLIS.AuthorizedAdoption.WorkerClaimSemantics: PASS
- ALLIS.AuthorizedAdoption.T12DC: PASS
- ALLIS.AuthorizedAdoption.TerminalizationSemantics: PASS
- ALLIS.AuthorizedAdoption.P12C09: PASS
- H384: PASS
- HilbertJcpSeparationR3: PASS
- ALLIS.Computational.HilbertFoundations: PASS
- ALLIS.ProductionClosure.Authority: PASS
- ALLIS.ProductionClosure.Conversation: PASS
- ALLIS.ProductionClosure.Storage: PASS
- ALLIS.ProductionClosure.Cutover: PASS
- ALLIS.Computational.CognitiveComposition: PASS
- ALLIS.Computational.DualCortex: PASS
- ALLIS.ProductionClosure.Signing: PASS
- ALLIS.ProductionClosure.System: PASS
- ALLIS.Computational.GatewayLifecycle: PASS
- ALLIS.Computational.GBIM: PASS
- ALLIS.Computational.DGM: PASS
- ALLIS.Computational.Comprehensive: PASS
- ALLIS.Computational.TensorComposition: PASS
- ALLIS.ConversationalAdmission.Types: PASS
- ALLIS.ConversationalAdmission.Semantics: PASS
- ALLIS.ConversationalAdmission.TChatA: PASS
- ALLIS.ConversationalAdmission.TChatB: PASS
- ALLIS.ConversationalAdmission.TChatC: PASS
- ALLIS.ConversationalAdmission.TChatD: PASS
- ALLIS.ConversationalAdmission.TChatE: PASS
- ALLIS.ConversationalAdmission.TChatF: PASS
- ALLIS.ConversationalAdmission: PASS
- ALLIS: PASS
- ALLISAuthorization: PASS
- CommonsProofs.HCommons: PASS
- CommonsProofs.Noninvertibility: PASS
- CommonsProofs.Orthogonality: PASS
- CommonsProofs: PASS
- ALLISConsolidated: PASS
- Regression: PASS
- CostModel: PASS
- Approximation: PASS
- EndToEnd: PASS
- Executable: PASS
- Certificate: PASS
- CachedCertificate: PASS
- TensorNetwork: PASS
- Handoff: PASS
- Evolution: PASS
- Geometry: PASS
- JointEvolution: PASS
- GaugeTransport: PASS
- Adaptive: PASS
- EpistemicBoundary: PASS
- RelationalInterval: PASS
- SourceBudget: PASS
- IntegratedQualification: PASS
- ALLISR16: PASS
- ALLIS.R16A.CivicBinding: PASS
- ALLISR16A: PASS
- ALLIS.R16B.StateCoordinates: PASS
- ALLISR16B: PASS
- ALLIS.R16C.PartialEvolution: PASS
- ALLISR16C: PASS
- ALLIS.R16D.ThresholdCognition: PASS
- ALLISR16D: PASS
- ALLIS.R16E.ExecutableThreshold: PASS
- ALLISR16E: PASS
- ALLIS.R16F.ExecutableReview: PASS
- ALLISR16F: PASS
- CommonsProofs.Basic: PASS
- CompleteAxiomAudit: PASS
- AmendmentTransition: PASS

## How one question is answered in the live release (new)

- Result: **PASS**
- Files rebuilt from source: 1 of 1
- Theorems stated and checked: 15 (39 with Lean's own helper facts)
- Source list SHA-256: `4c4054f106f10de9a1dc99cb80621218071f075e22afd135746833eb94b39056`
- Axioms used: none (22), propext (9), propext,Quot.sound (8)

What these prove, about the rules as written in Lean:

- The graphics card never holds more than one model, and the processor never more than two, in any order of events.
- A model is never asked without permission, and an answer is used only if permission was there before and after.
- The final writer gets text only when all 21 answers are there, and gets all of them.
- The waiting line never passes 12, and joining never moves anyone already waiting.
- Only the owner of a question can see its answer.
- An unfinished model answer holds everything that comes after it.

They were written after the release was built and are not part of its signed proof files. The programs they describe:

- `allis_model_lanes.py`: `55e8b926dce353fc5250980af82ce84326c9a532d2d3ce6faa2f3b988802bf4a`
- `request_observation.py`: `8032e4f2949697ac340bd181646e617844f211f7d6268f2462e447f8e2267d64`
- `application/ordinary_collective_runtime.py`: `ddf03aaa3b66495627189f9bddf241c8e2bbdf47845ee743fa60db5b9620a66d`

- LiveTurn: PASS

## H_people as a Hilbert space (new, with the three Hilbert files it is built on)

- Result: **PASS**
- Files rebuilt from source: 4 of 4
- Theorems stated and checked: 76 (127 with Lean's own helper facts)
- Source list SHA-256: `29a95466389c01ec76b3a6accf8392218f799ef9f2ef553ef26eb8ff94640ab7`
- Axioms used: none (56), propext,Classical.choice,Quot.sound (52), propext (19)

What the new `HPeople` file proves, about H_people as defined there:

- It is complete, so it is a true Hilbert space, with 384 dimensions for every person.
- Two different people's memories are always at right angles, so they never overlap.
- Saving a memory changes only its owner's part. Forgetting empties one person's part and leaves everyone else's alone.
- Only the owner can read, and only with retrieval and disclosure permission that is not revoked and not used up.
- What is read is exactly the reader's own part, and it reveals nothing about anyone else.
- A one-time permission works once.
- Permission to read is not permission to put H_people in the packet the models share.

Giving each person their own 384-dimensional part is a choice made in this file, on top of the owner's earlier definitions. The running system stores private memories as records with permissions, not as a vector in this space. This file was written after the release and is not part of its signed proof files.

- H384: PASS
- HilbertJcpSeparationR3: PASS
- ALLIS.Computational.HilbertFoundations: PASS
- HPeople: PASS

## What this does and does not show

Lean checked every proof listed here, from source. Library packages were used as already compiled. The proofs are about the rules as written in Lean. They do not prove that the running programs follow those rules, that ALLIS's answers are true, or that the system is secure, and this is not an independent formal review.
