module

public import TrueFourCycleOriginalFilteredFunctional
public import TrueFourCycleHigherOffFiniteCells
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.PrefixMixture
open scoped BigOperators Classical
noncomputable section

/-- Stamp each actual accepted prefix by exactly one induced-root cell.
One may certify clock mass with a different deterministic seed on each
cell; no conditioning on that cell or division by its probability. -/
theorem higher_off_prefix_fixed_cells_sum {W C : Type*} [Fintype C] [DecidableEq C]
    (D : OutcomeLaw W) (cell : W→C) (good : W→Bool)
    (loss : W→ℝ) (budget : C→ℝ)
    (hBudget : ∀ c, mean D (fun w => if good w && decide (cell w=c) then |loss w| else 0)
      ≤ budget c) :
    |mean D (fun w => if good w then loss w else 0)| ≤ ∑ c, budget c := by
  have hAbs : |mean D (fun w => if good w then loss w else 0)| ≤
      mean D (fun w => if good w then |loss w| else 0) := by
    unfold mean
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply sum_le_sum
    intro w hw
    have hW := D.weight_nonneg w hw
    cases h : good w <;> simp [h,abs_mul,abs_of_nonneg hW]
  have hSplit : mean D (fun w => if good w then |loss w| else 0) =
      ∑ c, mean D (fun w => if good w && decide (cell w=c) then |loss w| else 0) := by
    unfold mean
    rw [sum_comm]
    apply sum_congr rfl
    intro w hw
    rw [← mul_sum]
    congr 1
    rw [sum_eq_single (cell w)]
    · simp
    · intro c _ hc
      simp [hc,Ne.symm hc]
    · simp
  exact hAbs.trans (hSplit.trans_le (sum_le_sum (fun c _ => hBudget c)))

/-- Same bounded-density passive factors can be applied in the genuine
prefix sum, after the shared tape has already been transported to rank. -/
theorem higher_off_prefix_passive_budget {W C : Type*}
    (D : OutcomeLaw W) (cell : W→C) (c : C) [DecidableEq C]
    (good : W→Bool) (debt passive : W→ℝ) (r : ℝ)
    (_hR : 0≤r) (hDebt : ∀ w,0≤debt w)
    (hPassive : ∀ w,good w=true → cell w=c → |passive w|≤r) :
    mean D (fun w => if good w && decide (cell w=c) then |passive w| *debt w else 0) ≤
      r*mean D (fun w => if good w && decide (cell w=c) then debt w else 0) := by
  unfold mean
  rw [mul_sum]
  apply sum_le_sum
  intro w hw
  rw [← mul_assoc r, mul_comm r (D.weight w),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (D.weight_nonneg w hw)
  by_cases h : good w=true ∧ cell w=c
  · simp only [h.1,h.2,decide_true,Bool.and_self,if_true]
    exact mul_le_mul_of_nonneg_right (hPassive w h.1 h.2) (hDebt w)
  · have hFalse : (good w && decide (cell w=c))=false := by
      cases hg : good w
      · simp [hg]
      · simp [hg,show cell w≠c from fun hc=>h ⟨hg,hc⟩]
    simp [hFalse]

#print axioms higher_off_prefix_fixed_cells_sum
#print axioms higher_off_prefix_passive_budget
end
end JSP960.TrueFourCycle
