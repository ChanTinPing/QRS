module

public import TrueFourCycleIndependentOffFreshJointUniformPhysicalCalibration
public import TrueFourCycleIndependentOffFreshForkScheduleExactCard
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Converse of the checked positive-spine antitone implication:
inside the original horizon, monotone actual ancestor coordinates
are sufficient for a positive spine. The strict chamber ordering
will later discharge injective ties only almost surely. -/
theorem off_fresh_positive_spine_of_order
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (W : DegreeGateWord)
    (hPos : ∀ i : Fin W.length,0<C (degreeGateAncestorAt W i))
    (hUp : ∀ i : Fin W.length,C (degreeGateAncestorAt W i)≤s)
    (hMono : Antitone (fun i : Fin W.length=> C (degreeGateAncestorAt W i))) :
    DegreeGatePositiveSpine C s W := by
  induction W generalizing C s with
  | nil => trivial
  | cons a W ih =>
    obtain ⟨t,r⟩ := a
    have hA (i : Fin W.length) :
        degreeGateAncestorAt ((t,r)::W) i.succ =
          degreeGatePrependCandidate [(t,r)] (degreeGateAncestorAt W i) := by
      rw [degreeGateAncestorAt,degreeGateAncestorAt]
      rfl
    have : NeZero ((t,r)::W).length := ⟨by simp⟩
    have hZ : degreeGateAncestorAt ((t,r)::W) 0=([],t) := by
      simp [degreeGateAncestorAt]
    have hP := hPos 0
    have hU := hUp 0
    rw [hZ] at hP hU
    refine ⟨hP,hU,ih (C∘degreeGatePrependCandidate [(t,r)]) (C ([],t)) ?_ ?_ ?_⟩
    · intro i
      simpa only [hA, Function.comp_apply] using hPos i.succ
    · intro i
      have hI : (0 : Fin ((t,r)::W).length) ≤ i.succ := Nat.zero_le _
      simpa only [hA,hZ,Function.comp_apply] using hMono hI
    · intro i j hij
      have hk : i.succ ≤ j.succ := Fin.succ_le_succ_iff.mpr hij
      simpa only [hA,Function.comp_apply] using hMono hk

#print axioms off_fresh_positive_spine_of_order
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
