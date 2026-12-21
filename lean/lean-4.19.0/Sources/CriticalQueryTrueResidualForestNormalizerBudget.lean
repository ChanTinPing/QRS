module

public import CriticalQueryTrueResidualForestDegreeTilt
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {I X : Type*} [DecidableEq I]

/-- Summing all first-order terms first leaves only the degree-field bias:
the child factors have exactly zero mean. -/
theorem forest_normalizer_budget (H : Finset X) (w : X → ℝ) (s : Finset I)
    (u : I → X → ℝ) (eta b : ℝ)
    (hw : ∀ x ∈ H, 0 ≤ w x) (hw1 : ∑ x ∈ H, w x = 1)
    (hu : ∀ x ∈ H, ∑ i ∈ s, |u i x| ≤ b)
    (hlin : |∑ i ∈ s, forestExpect H w (u i)| ≤ eta) :
    |forestExpect H w (fun x => ∏ i ∈ s, (1+u i x)) - 1| ≤ eta +
      Real.exp b * (∑ i ∈ s, Real.sqrt (forestExpect H w (fun x => (u i x)^2)))^2 := by
  let p := forestExpect H w (fun x => ∏ i ∈ s, (1+u i x))
  let a := ∑ i ∈ s, forestExpect H w (u i)
  have he : forestExpect H w (fun x => ∑ i ∈ s, u i x) = a := by
    simp only [a, forestExpect, mul_sum]
    exact sum_comm
  have hM : |p-1-a| ≤ Real.exp b *
      (∑ i ∈ s, Real.sqrt (forestExpect H w (fun x => (u i x)^2)))^2 := by
    rw [← he]
    exact forest_product_mean s H w u b hw hw1 hu
  change |p-1| ≤ _
  calc
    _ = |a+(p-1-a)| := by congr 1; ring
    _ ≤ |a|+|p-1-a| := abs_add_le _ _
    _ ≤ _ := add_le_add hlin hM

end
end JSP960.CriticalQuery.FixedSample
