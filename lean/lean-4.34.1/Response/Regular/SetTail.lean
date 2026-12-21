module

public import Response.Regular.SetTailPoint
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {p z M : ℝ}

/-- Sum over all large colour subsets in the actual finite remainder.
No lower bound on a joint cell is needed. -/
theorem set_tail (hp : 0 < p) (hl : p ≤ 1/2) (small : Fintype.card C*p < 1)
    (hq : q p (Fintype.card C) ≠ 0) (lo : 0 ≤ z) (hi : z ≤ 1)
    (T : Labels C → Labels C → ℝ) (nt : ∀ a b, 0 ≤ T a b) (a : Labels C)
    (norm : ∑ b, letterBase p a b * T a b = 1) (hm : 1 ≤ M)
    {b t : ℝ} (ht : 1 ≤ t) (d n : ℕ)
    (lm : ∀ i ∈ alternatives a.1, b ≤ ∑ x : Labels C, if x.1 = i then bareInput p T a z x else 0)
    (ln : ∀ i ∈ alternatives a.2, b ≤ ∑ x : Labels C, if x.2 = i then bareInput p T a z x else 0) :
    t^n * (∑ I ∈ starSets a.1, ∑ J ∈ starSets a.2,
      if 2*n ≤ I.card+J.card then setCost p d T a z M I J else 0) ≤
      exp 2 * (((d+1:ℕ):ℝ)*maskVariation p T a)^2 *
        (2 * exp ((Fintype.card C:ℝ) * (t*(1+2*M*exp 1)^2*exp (-((d+1:ℕ):ℝ)*b)))) := by
  obtain ⟨np,unit⟩ := bare_law hp hl small hq lo hi T nt a norm
  have u : 0 < M := by linarith
  have e := exp_pin_tail Prod.fst Prod.snd _ np unit
    (Finset.erase_subset a.1 (hardSet C)) (Finset.erase_subset a.2 (hardSet C))
    lm ln (show 0 ≤ 2*M*exp 1 by positivity) ht (Nat.cast_nonneg (d+1)) n
  rw [hard_card] at e
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (by positivity))
  rw [mul_left_comm _ (t^n)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
  have subset (i : Option C) : starSets i ⊆ (alternatives i).powerset :=
    fun _ h => Finset.mem_powerset.mpr (star_set_bounds i h).1
  have nn (I J : Finset (Option C)) :
      0 ≤ (if 2*n ≤ I.card+J.card then setCost p d T a z M I J else 0) := by
    unfold setCost
    split <;> positivity
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (subset a.1)
    (fun I _ _ => Finset.sum_nonneg fun J _ => nn I J)) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (subset a.2) (fun J _ _ => nn I J)).trans
    (Finset.sum_le_sum fun J _ => set_tail_point hp hl small T a hm np d n I J)

end Response.Regular
