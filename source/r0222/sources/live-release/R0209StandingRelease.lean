namespace ALLIS.R0209StandingRelease

/-- Abstract point-in-time admission conditions; not a Python/SQLite refinement. -/
structure Gates where
  adopted : Bool
  signed : Bool
  approvalCurrent : Bool
  journal : Bool
  release : Bool
  scopeMatches : Bool

def permitted (g : Gates) : Prop :=
  g.adopted = true ∧ g.signed = true ∧ g.approvalCurrent = true ∧
  g.journal = true ∧ g.release = true ∧ g.scopeMatches = true

theorem journalOnlyDenied (g : Gates) (h : g.release = false) : ¬ permitted g := by
  intro p
  have hr := p.2.2.2.2.1
  rw [h] at hr
  cases hr

theorem revokedDenied (g : Gates) (h : g.approvalCurrent = false) : ¬ permitted g := by
  intro p
  have hr := p.2.2.1
  rw [h] at hr
  cases hr

theorem unadoptedDenied (g : Gates) (h : g.adopted = false) : ¬ permitted g := by
  intro p
  have ha := p.1
  rw [h] at ha
  cases ha

def delivery (pre post : Gates) (durableStage09 : Bool) : Prop :=
  permitted pre ∧ durableStage09 = true ∧ permitted post

theorem deliveryRequiresCurrentPost (pre post : Gates) (ack : Bool)
    (h : delivery pre post ack) : post.approvalCurrent = true :=
  h.2.2.2.2.1

theorem deliveryRequiresAck (pre post : Gates) (ack : Bool)
    (h : delivery pre post ack) : ack = true := h.2.1

#print axioms journalOnlyDenied
#print axioms revokedDenied
#print axioms unadoptedDenied
#print axioms deliveryRequiresCurrentPost
#print axioms deliveryRequiresAck
end ALLIS.R0209StandingRelease
