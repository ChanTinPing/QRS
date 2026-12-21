module

public import Response.Regular.PinCost
@[expose] public section

noncomputable section
namespace Response.Regular
variable {ι D X : Type*} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]

theorem discounted_embeddings (S : Finset X) (code : X → ι → D)
    (inj : Set.InjOn code S) (cost : ι → D → ℕ) (r : ℕ)
    (limit : ∀ x ∈ S, (∑ i, cost i (code x i)) ≤ r)
    (f : ι → D → ℝ) (nonneg : ∀ i j, 0 ≤ f i j) {M : ℝ} (hm : 1 ≤ M) :
    (∑ x ∈ S, ∏ i, f i (code x i)) ≤
      M^r * ∏ i, ∑ t, f i t / M^(cost i t) := by
  have p : 0 < M := by linarith
  let g := fun (a : ι → D) => ∏ i, f i (a i) / M^(cost i (a i))
  have n (a) : 0 ≤ g a :=
    Finset.prod_nonneg fun i _ => div_nonneg (nonneg _ _) (by positivity)
  rw [Fintype.prod_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (f:=g) (Finset.subset_univ (S.image code))
      (fun j _ _ => n j)) (by positivity))
  rw [Finset.sum_image inj,Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm (limit x hx)) (n _))
  unfold g
  rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,mul_div_cancel₀ _ (by positivity)]

end Response.Regular
