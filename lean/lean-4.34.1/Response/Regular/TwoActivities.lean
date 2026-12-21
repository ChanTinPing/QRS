module

public import Response.Regular.MarkedProduct
public import Response.Regular.StarSetCost
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C]

theorem two_activities (a : Labels C) (p : Labels C → ℝ) (norm : ∑ i, p i = 1)
    {A d h z y : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ d) (hh : 0 ≤ h)
    (hz : 1 ≤ z) (hy : 1 ≤ y) (power : z^(pairDegree a) ≤ y^64)
    (cap : ∀ i ∈ alternatives a.1, ∀ j ∈ alternatives a.2,
      (∑ l : Labels C, if l.1 = i ∧ l.2 = j then p l else 0) ≤ h) :
    z^(pairDegree a) * (∑ I ∈ starSets a.1, ∑ J ∈ starSets a.2,
      A^(I.card+J.card)*exp (-d*(1-avoidPair Prod.fst Prod.snd p I J))) ≤
    (∑ I ∈ (alternatives a.1).powerset, ∏ i ∈ I, markedWeight Prod.fst p (z*A) d h i) *
    (∑ J ∈ (alternatives a.2).powerset, ∏ j ∈ J, markedWeight Prod.snd p (z*A) d h j) +
    (1/y^64)*(∑ I ∈ (alternatives a.1).powerset, ∑ J ∈ (alternatives a.2).powerset,
      (y*A)^(I.card+J.card)*exp (-d*(1-avoidPair Prod.fst Prod.snd p I J))) := by
  have z0 : 0 < z := by linarith
  have y0 : 0 < y := by linarith
  have sub (b : Option C) : starSets b ⊆ (alternatives b).powerset :=
    fun _ s => Finset.mem_powerset.mpr (star_set_bounds b s).1
  let f := fun (I J : Finset (Option C)) =>
    (∏ i ∈ I, markedWeight Prod.fst p (z*A) d h i) *
    (∏ j ∈ J, markedWeight Prod.snd p (z*A) d h j) +
    (1/y^64)*((y*A)^(I.card+J.card)*exp (-d*(1-avoidPair Prod.fst Prod.snd p I J)))
  have nn (I J) : 0 ≤ f I J := by unfold f markedWeight; positivity
  refine le_trans (b:=∑ I ∈ starSets a.1, ∑ J ∈ starSets a.2, f I J) ?_ ?_
  · simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun I i => Finset.sum_le_sum fun J j => ?_
    obtain ⟨si,mi⟩ := star_set_bounds _ i
    obtain ⟨sj,mj⟩ := star_set_bounds _ j
    unfold f
    by_cases few : I.card+J.card ≤ 128
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      refine le_trans ?_ (weighted_avoid Prod.fst Prod.snd p norm I J (mul_nonneg z0.le ha)
        hd hh (fun u hu v hv => cap u (si hu) v (sj hv)) few)
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz
        (show pairDegree a ≤ _ from Nat.add_le_add mi mj)) (by positivity)
    · refine le_add_of_nonneg_of_le (by unfold markedWeight; positivity) ?_
      rw [mul_pow,← mul_assoc (1/y^64),← mul_assoc (1/y^64),mul_assoc _ (A^_)]
      refine mul_le_mul_of_nonneg_right (power.trans ?_) (by positivity)
      rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity),← pow_add]
      exact pow_le_pow_right₀ hy (by omega)
  · refine le_trans (b:=∑ I ∈ (alternatives a.1).powerset, ∑ J ∈ (alternatives a.2).powerset, f I J)
      ((Finset.sum_le_sum fun I _ => Finset.sum_le_sum_of_subset_of_nonneg (sub a.2)
        (fun J _ _ => nn I J)).trans (Finset.sum_le_sum_of_subset_of_nonneg (sub a.1)
        (fun I _ _ => Finset.sum_nonneg fun J _ => nn I J))) ?_
    simp only [f,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
    exact le_rfl

end Response.Regular
