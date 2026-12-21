module

public import SATReverseNativeQueueSkeleton
@[expose] public section

/-! A local path credit on the **original** bounded native scan pays
all visited node charges, with any leftover credit nonnegative. Local
pay and credit may read the entire realized trace (including the
ancestral named addresses), not just a displayed label. This ledger
does not use the concealed scan's prefix distributions. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory BigOperators
open Set Filter MeasureTheory ProbabilityTheory Finset
namespace Response.SATModel.ReverseReport

variable {J : Type} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]

theorem native_queue_original_ledger (W : ActualWordSides J) (D : ℕ) (root : NativeQueueJob J)
    (pay credit : ∀ n,LiveHistory (NativeQueueLetter J) n→ℝ≥0∞)
    (hLocal : ∀ j h,pay j h +
        (∫⁻ x,credit (j+1) (h,x) ∂nativeQueueKernel W D root j h)≤credit j h) :
    ∀ n,(∑ j∈range n,∫⁻ h,pay j h ∂markedTrace (nativeQueueKernel W D root) j)+
      (∫⁻ h,credit n h ∂markedTrace (nativeQueueKernel W D root) n) ≤ credit 0 () := by
  let K := nativeQueueKernel W D root
  let _ : ∀ j,IsMarkovKernel (K j) := fun j=>nativeQueueKernel_markov W D root j
  have hStep (j : ℕ) :
      (∫⁻ h,pay j h ∂markedTrace K j)+(∫⁻ h,credit (j+1) h ∂markedTrace K (j+1))≤
        ∫⁻ h,credit j h ∂markedTrace K j := by
    have hM : Measurable (fun h : LiveHistory (NativeQueueLetter J) j × NativeQueueLetter J =>
        credit (j+1) h) := measurable_of_countable _
    change (∫⁻ h,pay j h ∂markedTrace K j)+
      (∫⁻ h,credit (j+1) h ∂(markedTrace K j ⊗ₘ K j))≤_
    rw [Measure.lintegral_compProd hM,← lintegral_add_left (measurable_of_countable (pay j))]
    exact lintegral_mono (hLocal j)
  intro n
  change _ + (∫⁻ h, credit n h ∂markedTrace K n)≤_
  induction n with
  | zero =>
    simp only [sum_range_zero, zero_add, markedTrace]
    rw [lintegral_dirac]
  | succ n ih =>
    rw [sum_range_succ,add_assoc]
    exact (add_le_add le_rfl (hStep n)).trans ih

theorem native_queue_original_bill (W : ActualWordSides J) (D : ℕ) (root : NativeQueueJob J)
    (pay credit : ∀ n,LiveHistory (NativeQueueLetter J) n→ℝ≥0∞)
    (hLocal : ∀ j h,pay j h +
        (∫⁻ x,credit (j+1) (h,x) ∂nativeQueueKernel W D root j h)≤credit j h)
    (n : ℕ) :
    (∑ j∈range n,∫⁻ h,pay j h ∂markedTrace (nativeQueueKernel W D root) j) ≤ credit 0 () :=
  (le_add_right le_rfl).trans (native_queue_original_ledger W D root pay credit hLocal n)

#print axioms native_queue_original_bill
end Response.SATModel.ReverseReport

