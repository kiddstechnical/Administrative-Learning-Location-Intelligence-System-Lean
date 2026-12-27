import Lean

namespace ALLIS

/-
A mathematical authorization model.

This does not import or certify the deployed Python
implementation. Runtime conformance must be proved
separately against its actual release contract.
-/

structure MAR where
  subject : String
  subjectSigned : Prop
  guardianSigned : Prop
  purposeAllowed : Prop
  recipientAllowed : Prop
  runtimeValid : Prop
  projectionAllowed : Prop
  ledgerValid : Prop

def Authorized (subject : String)
    (receipt : Option MAR) : Prop :=
  ∃ r : MAR,
    receipt = some r ∧
    r.subject = subject ∧
    r.subjectSigned ∧
    r.guardianSigned ∧
    r.purposeAllowed ∧
    r.recipientAllowed ∧
    r.runtimeValid ∧
    r.projectionAllowed ∧
    r.ledgerValid

theorem missing_receipt_denied
    (subject : String) :
    ¬ Authorized subject none := by
  intro h
  rcases h with ⟨r, hr, _⟩
  cases hr

theorem other_subject_denied
    (subject : String)
    (receipt : MAR)
    (mismatch : receipt.subject ≠ subject) :
    ¬ Authorized subject (some receipt) := by
  intro h
  rcases h with ⟨candidate, hReceipt, hSubject, _⟩
  have same : receipt = candidate :=
    Option.some.inj hReceipt
  apply mismatch
  calc
    receipt.subject = candidate.subject := by
      rw [same]
    _ = subject := hSubject

theorem subject_signature_required
    (subject : String)
    (receipt : MAR)
    (h : Authorized subject (some receipt)) :
    receipt.subjectSigned := by
  rcases h with ⟨candidate, hReceipt, _, hSigned, _⟩
  have same : receipt = candidate :=
    Option.some.inj hReceipt
  rw [same]
  exact hSigned

theorem guardian_signature_required
    (subject : String)
    (receipt : MAR)
    (h : Authorized subject (some receipt)) :
    receipt.guardianSigned := by
  rcases h with
    ⟨candidate, hReceipt, _, _, hSigned, _⟩
  have same : receipt = candidate :=
    Option.some.inj hReceipt
  rw [same]
  exact hSigned

theorem authorized_receipt_requirements
    (subject : String)
    (receipt : MAR)
    (h : Authorized subject (some receipt)) :
    receipt.subject = subject ∧
    receipt.subjectSigned ∧
    receipt.guardianSigned ∧
    receipt.purposeAllowed ∧
    receipt.recipientAllowed ∧
    receipt.runtimeValid ∧
    receipt.projectionAllowed ∧
    receipt.ledgerValid := by
  rcases h with ⟨candidate, hReceipt, hConditions⟩
  have same : receipt = candidate :=
    Option.some.inj hReceipt
  rw [same]
  exact hConditions

end ALLIS
