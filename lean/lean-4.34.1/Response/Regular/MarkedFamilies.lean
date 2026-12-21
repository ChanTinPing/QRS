module

public import Response.Regular.EndpointMarks
@[expose] public section

open Finset Real
noncomputable section
namespace Response.Regular
variable {V E : Type} [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
theorem marked_sum (l r : E → V) {s : Finset E} {u : Finset V} {y : V → ℝ}
    (hl : ∀ e ∈ s, l e ∈ u) (hr : ∀ e ∈ s, r e ∈ u)
    (hy : ∀ v ∈ u, 1 ≤ y v) {w : ℝ} (hw : 0 ≤ w) :
    (∑ e ∈ s, w * (√(y (l e)) * √(y (r e)))) ≤
      ∑ v ∈ u, w * endpointCount l r s v / 2 * y v := by
  calc
    _ ≤ ∑ e ∈ s, w * ((y (l e) + y (r e)) / 2) := by
      refine sum_le_sum fun e he => mul_le_mul_of_nonneg_left ?_ hw
      nlinarith only [sq_nonneg (√(y (l e)) - √(y (r e))),
        sq_sqrt (zero_le_one.trans (hy _ (hl e he))),
        sq_sqrt (zero_le_one.trans (hy _ (hr e he)))]
    _ = _ := by
      simp only [div_eq_mul_inv]
      rw [← mul_sum, ← Finset.sum_mul,sum_add_distrib,
        endpoint_sum l y hl,endpoint_sum r y hr,← sum_add_distrib,
        Finset.sum_mul,Finset.mul_sum]
      refine sum_congr rfl fun v _ => ?_
      unfold endpointCount
      rw [Nat.cast_add]
      ring

theorem marked_families (l r : E → V) {s : Finset E} {u : Finset V} {y : V → ℝ}
    (hl : ∀ e ∈ s, l e ∈ u) (hr : ∀ e ∈ s, r e ∈ u)
    (hy : ∀ v ∈ u, 1 ≤ y v) {w : ℝ} (hw : 0 ≤ w)
    {A : Finset (Finset E)} (sub : ∀ a ∈ A, a ⊆ s)
    (deg : ∀ a ∈ A, ∀ v ∈ u, 2 ≤ endpointCount l r a v) :
    (∑ a ∈ A, w^a.card) * (∏ v ∈ u, y v) ≤
      exp (∑ v ∈ u, w * endpointCount l r s v / 2 * y v) := by
  let f := fun e => w * (√(y (l e)) * √(y (r e)))
  have fn (e) : 0 ≤ f e := by unfold f; positivity
  calc
    _ ≤ ∑ a ∈ A, ∏ e ∈ a, f e := by
      rw [sum_mul]
      refine sum_le_sum fun a ha => ?_
      unfold f
      rw [prod_mul_distrib, prod_const]
      exact mul_le_mul_of_nonneg_left (endpoint_mark_product l r
        (fun e he => hl e (sub a ha he)) (fun e he => hr e (sub a ha he))
        hy (deg a ha)) (by positivity)
    _ ≤ ∑ a ∈ s.powerset, ∏ e ∈ a, f e := sum_le_sum_of_subset_of_nonneg
      (fun a ha => mem_powerset.mpr (sub a ha)) (fun a _ _ => prod_nonneg fun e _ => fn e)
    _ ≤ exp (∑ e ∈ s, f e) := by
      rw [← prod_one_add,Real.exp_sum]
      exact prod_le_prod₀ (fun e _ => add_nonneg zero_le_one (fn e))
        (fun e _ => by simpa only [add_comm] using add_one_le_exp (f e))
    _ ≤ _ := exp_le_exp.mpr (marked_sum l r hl hr hy hw)

end Response.Regular
