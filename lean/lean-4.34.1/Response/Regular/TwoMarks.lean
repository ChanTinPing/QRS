module

public import Response.Regular.MarkedFamilies
@[expose] public section

open Finset Real
noncomputable section
namespace Response.Regular
variable {V E : Type} [DecidableEq V] [DecidableEq E]

theorem two_marks (l r : E → V) {s : Finset E} {u : Finset V} {x : V → ℝ}
    (hl : ∀ e ∈ s, l e ∈ u) (hr : ∀ e ∈ s, r e ∈ u)
    {w : ℝ} (hw : 0 < w)
    (cap : ∀ v ∈ u, w * endpointCount l r s v / 2 ≤ x v)
    {A : Finset (Finset E)} (sub : ∀ a ∈ A, a ⊆ s)
    (deg : ∀ a ∈ A, ∀ v ∈ u, 2 ≤ endpointCount l r a v) :
    (∑ a ∈ A, w^a.card) ≤ ∏ v ∈ u, exp (1 + x v) * x v := by
  rcases A.eq_empty_or_nonempty with e|⟨a,ha⟩
  · rw [e,sum_empty]
    exact prod_nonneg fun v hv => mul_nonneg (exp_pos _).le
      (le_trans (by positivity) (cap v hv))
  have xpos (v) (hv : v ∈ u) : 0 < x v := by
    have m := deg a ha v hv
    have p : 0 < endpointCount l r s v := lt_of_lt_of_le (lt_of_lt_of_le (by decide : 0 < (2:ℕ)) m)
      (Nat.add_le_add (card_le_card (filter_subset_filter _ (sub a ha)))
        (card_le_card (filter_subset_filter _ (sub a ha))))
    exact lt_of_lt_of_le (by positivity) (cap v hv)
  let y := fun v => 1 + (x v)⁻¹
  have hy (v) (hv : v ∈ u) : 1 ≤ y v := le_add_of_nonneg_right (inv_nonneg.mpr (xpos v hv).le)
  have yp (v) (hv : v ∈ u) := zero_lt_one.trans_le (hy v hv)
  have eq (v) (hv : v ∈ u) : x v * y v = 1 + x v := by
    unfold y
    rw [mul_add,mul_one,mul_inv_cancel₀ (xpos v hv).ne',add_comm]
  apply le_of_mul_le_mul_right _ (prod_pos yp)
  refine (marked_families l r hl hr hy hw.le sub deg).trans ?_
  rw [← prod_mul_distrib,exp_sum]
  refine prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun v hv => ?_
  rw [mul_assoc,eq v hv]
  exact (exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (cap v hv)
    (yp v hv).le).trans_eq (eq v hv))).trans
      (le_mul_of_one_le_right (exp_pos _).le (le_add_of_nonneg_right (xpos v hv).le))

end Response.Regular
