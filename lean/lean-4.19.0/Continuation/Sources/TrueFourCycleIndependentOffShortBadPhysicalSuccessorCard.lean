module

public import TrueFourCycleIndependentOffShortFirstRejectSameClockBudget
public import TrueFourCycleIndependentOffNativeGateMultiplicity
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Actual forbidden successors, not just rejected labels. A given
old third label determines at most one physical offer, and its exit
must be one of the two non-parent resources. -/
def offShortBadPhysicalSuccessors
    (T : Finset Offer) (x y : ℕ) (seen : Finset ℕ) : Finset (Offer×Edge) :=
  ((offFreshIncidentOffers T x y).filter
    (fun τ=>degreeGateThird (canonicalEdge x y) τ∈seen)).biUnion
      (fun τ=>(faceEdges τ \ {canonicalEdge x y}).image (fun e=>(τ,e)))

theorem off_short_bad_physical_successors_card
    (T : Finset Offer) (x y : ℕ) (seen : Finset ℕ) :
    (offShortBadPhysicalSuccessors T x y seen).card≤2*seen.card := by
  let F := ((offFreshIncidentOffers T x y).filter
    (fun τ=>degreeGateThird (canonicalEdge x y) τ∈seen))
  unfold offShortBadPhysicalSuccessors
  calc
    _ ≤ ∑ τ∈F,((faceEdges τ \ {canonicalEdge x y}).image (fun e=>(τ,e))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _τ∈F,2 := by
      apply Finset.sum_le_sum
      intro τ hτ
      have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2
      refine Finset.card_image_le.trans ?_
      simpa only [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (mem_faceEdges.mpr h)),
        faceEdges_card,Finset.card_singleton] using (show 3-1 ≤ (2:ℕ) by decide)
    _ ≤ 2*seen.card := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left 2
        (off_native_equal_focus_old_tip_card T x y seen)

end
end JSP960.TrueFourCycle
