module

public import Response.Regular.WeightedAvoid
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {C D : Type*} [DecidableEq C] [Fintype D]

theorem marked_product (π : D → C) (p : D → ℝ) (S R : Finset C)
    {B d h b c k L : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ d) (hk : 0 < k)
    (size : (S.card:ℝ) ≤ k) (few : (R.card:ℝ) ≤ L)
    (low : ∀ i ∈ S, b ≤ marginal π p i)
    (high : ∀ i ∈ S \ R, c ≤ marginal π p i)
    (u : B * exp (-d*(b-32*h)) ≤ 1)
    (v : B * exp (-d*(c-32*h)) ≤ 1/k) :
    (∑ I ∈ S.powerset, ∏ i ∈ I, markedWeight π p B d h i) ≤ exp (1+L) := by
  let f := markedWeight π p B d h
  have w {x : ℝ} {i : C} (e : x ≤ marginal π p i) :
      f i ≤ B * exp (-d*(x-32*h)) :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (sub_le_sub e le_rfl) (neg_nonpos.mpr hd))) hb
  have point (i) (hi : i ∈ S) : f i ≤ 1/k + if i ∈ R then 1 else 0 := by
    split
    next h => exact le_add_of_nonneg_of_le (by positivity) ((w (low i hi)).trans u)
    next h => simpa using (w (high i (Finset.mem_sdiff.mpr ⟨hi,h⟩))).trans v
  rw [← Finset.prod_one_add]
  refine (Finset.prod_le_prod₀ (fun i _ => add_nonneg zero_le_one (mul_nonneg hb (exp_pos _).le))
    (fun i _ => show 1+f i ≤ exp (f i) by rw [add_comm]; exact add_one_le_exp _)).trans ?_
  rw [← exp_sum,exp_le_exp]
  refine (Finset.sum_le_sum point).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,mul_one]
  refine add_le_add ?_ (le_trans ?_ few)
  · rw [← mul_div_assoc,mul_one]
    exact (div_le_one hk).mpr size
  · exact_mod_cast Finset.card_le_card (show S.filter (· ∈ R) ⊆ R from
      fun i hi => (Finset.mem_filter.mp hi).2)

end Response.Regular
