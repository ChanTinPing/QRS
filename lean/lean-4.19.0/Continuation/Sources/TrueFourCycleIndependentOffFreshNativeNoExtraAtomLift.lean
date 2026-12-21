module

public import TrueFourCycleIndependentOffFreshJointUniformPhysicalCalibration
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Fresh visited rows can include the unchosen child, but the only
possible τ-focus on these rows is the original rim, since the fresh
tip is not an endpoint of any visited resource. The formal fibre
must also be paid: both selected parent resources have unique
addresses even if they paint the same physical rim. -/
theorem off_fresh_no_extra_atom_from_lift
    {R : Type*} (T : Finset Offer) (d : ℕ) (e rim : Edge) (p : Option Offer)
    (τ : Offer) (m n : DegreeGateWordOffer) (mR nR : R)
    (paint : R→Edge) (addr : R→DegreeGateWord)
    (hm : m=(addr mR,τ)) (hn : n=(addr nR,τ))
    (hLift : ∀ o∈degreeGateDirectRoster T d e p,
      DegreeGateSpineVisits e m.1 o.1 ∨ DegreeGateSpineVisits e n.1 o.1 →
      ∃ r,addr r=o.1 ∧ paint r=degreeGateWordEnd e o.1)
    (hNoFresh : ∀ r,paint r∈τ.edges→paint r=rim)
    (hFiber : ∀ r,paint r=rim → r=mR ∨ r=nR) :
    ∀ o∈degreeGateDirectRoster T d e p,
      DegreeGateSpineVisits e m.1 o.1 ∨ DegreeGateSpineVisits e n.1 o.1 →
      o.2=τ→DegreeGateClockCone o m ∨ DegreeGateClockCone o n := by
  intro o ho hV hType
  obtain ⟨r,ha,hP⟩ := hLift o ho hV
  have hInc := (degree_gate_direct_roster_spec T d e p o.1 o.2).mp ho
  have he : paint r∈τ.edges := by rw [hP,←hType]; exact hInc.2.2.2.2
  rcases hFiber r (hNoFresh r he) with hr|hr
  · left
    left
    rw [hm]
    exact Prod.ext (by simpa only [hr] using ha.symm) hType
  · right
    left
    rw [hn]
    exact Prod.ext (by simpa only [hr] using ha.symm) hType

#print axioms off_fresh_no_extra_atom_from_lift
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
