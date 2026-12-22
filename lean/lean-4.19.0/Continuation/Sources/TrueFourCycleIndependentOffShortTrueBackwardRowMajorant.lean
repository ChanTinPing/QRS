module

public import TrueFourCycleIndependentOffShortTrueRerootNormalizedCount
public import TrueFourCycleIndependentOffShortDecoratedTrunkPower
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Absolute positive backward trunk row mass, with both children
still counted at each true offer. The normalizing h is paid per step. -/
theorem off_short_true_backward_row_majorant
    (G : Graph) (T : Finset Offer) (hw : ∀ τ∈T,Eligible G τ)
    (h W : ℝ) (hh : 0<h) (hW : 0≤W)
    (hRow : ∀ e : CutEdge G, h⁻¹*(∑ τ : CutFace T,∑ j : CutEdge G,
      if e∈physicalFace G T hw τ ∧ j∈physicalFace G T hw τ ∧ j≠e
      then (1:ℝ) else 0) ≤ W) :
    ∀ k e, offFreshShortPhysicalTrunkWalk G T hw h (fun _=>1) k e≤W^k := by
  intro k
  induction k with
  | zero => intro e; simp [offFreshShortPhysicalTrunkWalk]
  | succ k ih =>
    intro e
    let A (τ : CutFace T) (j : CutEdge G) :=
      e∈physicalFace G T hw τ ∧ j∈physicalFace G T hw τ ∧ j≠e
    change h⁻¹*(∑ τ : CutFace T,∑ j : CutEdge G, if A τ j then
      offFreshShortPhysicalTrunkWalk G T hw h (fun _=>1) k j else 0)≤W^(k+1)
    calc
      _ ≤ h⁻¹*(∑ τ : CutFace T,∑ j : CutEdge G, if A τ j then W^k else 0) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun τ _=>Finset.sum_le_sum fun j _=>by
          split_ifs
          · exact ih j
          · exact le_rfl
      _ = (h⁻¹*(∑ τ : CutFace T,∑ j : CutEdge G, if A τ j then (1:ℝ) else 0))*W^k := by
        rw [mul_assoc]
        apply congrArg (fun x : ℝ => h⁻¹*x)
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro τ _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hA : A τ j
        · rw [ite_eq_left hA,ite_eq_left hA,one_mul]
        · rw [ite_eq_right hA,ite_eq_right hA,zero_mul]
      _ ≤ W^(k+1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right (hRow e) (pow_nonneg hW _)

end
end JSP960.TrueFourCycle
