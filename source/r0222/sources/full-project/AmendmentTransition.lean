
namespace ALLIS.R0222.AmendmentTransition

structure Evidence where
  issuerAuthorized : Bool
  implementationQualified : Bool
  exactReleaseBound : Bool
  administratorApproved : Bool
  guardianApproved : Bool
  currentClearance : Bool
  amendmentAdopted : Bool
  formalReviewed : Bool
  privacyReviewed : Bool
  connectedAcceptance : Bool
  persistentAdoption : Bool
  recoveryCleared : Bool
  deriving DecidableEq, Repr

def amendmentAllowed (e : Evidence) : Bool :=
  e.issuerAuthorized &&
  e.implementationQualified &&
  e.exactReleaseBound &&
  e.administratorApproved &&
  e.guardianApproved &&
  e.currentClearance

def productionAllowed (e : Evidence) : Bool :=
  amendmentAllowed e &&
  e.amendmentAdopted &&
  e.formalReviewed &&
  e.privacyReviewed &&
  e.connectedAcceptance &&
  e.persistentAdoption &&
  e.recoveryCleared


private theorem and_false_kernel (b : Bool) :
    (b && false) = false := by
  cases b <;> rfl

theorem no_amendment_without_issuer (e : Evidence)
    (h : e.issuerAuthorized = false) :
    amendmentAllowed e = false := by
  unfold amendmentAllowed
  rw [h] <;>
    (repeat rw [and_false_kernel]) <;> rfl

theorem guardian_denial_blocks_amendment (e : Evidence)
    (h : e.guardianApproved = false) :
    amendmentAllowed e = false := by
  unfold amendmentAllowed
  rw [h] <;>
    (repeat rw [and_false_kernel]) <;> rfl

theorem revocation_blocks_amendment (e : Evidence)
    (h : e.currentClearance = false) :
    amendmentAllowed e = false := by
  unfold amendmentAllowed
  rw [h] <;>
    (repeat rw [and_false_kernel]) <;> rfl

theorem no_production_without_amendment (e : Evidence)
    (h : e.amendmentAdopted = false) :
    productionAllowed e = false := by
  unfold productionAllowed
  rw [h] <;>
    (repeat rw [and_false_kernel]) <;> rfl

theorem no_production_without_connected_acceptance (e : Evidence)
    (h : e.connectedAcceptance = false) :
    productionAllowed e = false := by
  unfold productionAllowed
  rw [h] <;>
    (repeat rw [and_false_kernel]) <;> rfl

theorem no_production_without_persistent_adoption (e : Evidence)
    (h : e.persistentAdoption = false) :
    productionAllowed e = false := by
  unfold productionAllowed
  rw [h] <;>
    (repeat rw [and_false_kernel]) <;> rfl

theorem recovery_interlock_blocks_production (e : Evidence)
    (h : e.recoveryCleared = false) :
    productionAllowed e = false := by
  unfold productionAllowed
  rw [h] <;>
    (repeat rw [and_false_kernel]) <;> rfl

theorem guardian_denial_blocks_production (e : Evidence)
    (h : e.guardianApproved = false) :
    productionAllowed e = false := by
  unfold productionAllowed amendmentAllowed
  rw [h] <;>
    (repeat rw [and_false_kernel]) <;> rfl

#print axioms and_false_kernel
#print axioms no_amendment_without_issuer
#print axioms guardian_denial_blocks_amendment
#print axioms revocation_blocks_amendment
#print axioms no_production_without_amendment
#print axioms no_production_without_connected_acceptance
#print axioms no_production_without_persistent_adoption
#print axioms recovery_interlock_blocks_production
#print axioms guardian_denial_blocks_production

end ALLIS.R0222.AmendmentTransition
