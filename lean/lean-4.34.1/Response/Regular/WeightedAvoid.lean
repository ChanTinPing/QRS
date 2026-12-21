module

public import Response.Regular.TwoMass
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {C D : Type*} [DecidableEq C] [Fintype D]

def marginal (π : D → C) (p : D → ℝ) (i : C) := ∑ a, if π a = i then p a else 0
def markedWeight (π : D → C) (p : D → ℝ) (B d h : ℝ) (i : C) :=
  B * exp (-d*(marginal π p i-32*h))

theorem weighted_avoid (π σ : D → C) (p : D → ℝ) (norm : ∑ a, p a = 1)
    (I J : Finset C) {B d h : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ d) (hh : 0 ≤ h)
    (cap : ∀ i ∈ I, ∀ j ∈ J, (∑ a, if π a = i ∧ σ a = j then p a else 0) ≤ h)
    (few : I.card+J.card ≤ 128) :
    B^(I.card+J.card)*exp (-d*(1-avoidPair π σ p I J)) ≤
      (∏ i ∈ I, markedWeight π p B d h i)*(∏ j ∈ J, markedWeight σ p B d h j) := by
  have c := Finset.sum_le_sum fun i hi => Finset.sum_le_sum (cap i hi)
  simp only [Finset.sum_const,nsmul_eq_mul,pair_mass] at c
  have eq : 1 - avoidPair π σ p I J =
      (∑ a, if π a ∈ I then p a else 0) + (∑ a, if σ a ∈ J then p a else 0) -
      ∑ a, if π a ∈ I ∧ σ a ∈ J then p a else 0 := by
    unfold avoidPair
    rw [← norm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases u : π i ∈ I <;> by_cases v : σ i ∈ J <;> simp [u,v]
  have f : (I.card:ℝ) + J.card ≤ 128 := by exact_mod_cast few
  have u : (I.card:ℝ)*J.card ≤ ((I.card:ℝ)+J.card)*32 := by
    nlinarith only [sq_nonneg ((I.card:ℝ)-J.card),
      mul_le_mul_of_nonneg_left f (show (0:ℝ) ≤ (I.card:ℝ)+J.card by positivity)]
  simp only [markedWeight,marginal,Finset.prod_mul_distrib,Finset.prod_const,← Real.exp_sum,
    ← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,event_mass]
  rw [mul_mul_mul_comm (B^I.card),← pow_add,← exp_add,eq,← mul_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr hd))) (by positivity)
  linarith only [c,mul_le_mul_of_nonneg_right u hh]

end Response.Regular
