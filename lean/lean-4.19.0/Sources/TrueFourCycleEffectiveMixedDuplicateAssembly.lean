module

public import TrueFourCycleEffectiveMixedPositiveDuplicateMiddle
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

/-- Sum only the nonempty duplicated middle. Each arm budget is paid once:
long exterior first, and short exterior / long middle second. -/
theorem effective_mixed_duplicate_partition_sum {P Q X : ℝ}
    (hP : 0≤P) (hQ : 0≤Q) (hX : 0≤X) (hhalf : X≤1/2)
    (K n : ℕ) (A M S : ℕ→ℝ)
    (hA : ∀ k, A k≤P*(X^(k+1)/(((k+1).factorial:ℝ)^2)))
    (hM : ∀ k, K≤k+1 → M k≤Q*(X^(k+1)/(((k+1).factorial:ℝ)^2))) :
    (∑ k ∈ range n,(A k+if K≤k+1 then M k else S k)) ≤
      2*(P+Q)*X+∑ k∈range n,if K≤k+1 then 0 else S k := by
  let f := fun k : ℕ=>X^(k+1)/(((k+1).factorial:ℝ)^2)
  have hf (k) : 0≤f k := by unfold f; positivity
  calc
    _ ≤ ∑ k ∈ range n,((P+Q)*f k+(if K≤k+1 then 0 else S k)) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : K≤k+1
      · simp only [ite_eq_left hk,add_zero]
        have hh := add_le_add (hA k) (hM k hk)
        simpa only [←add_mul] using hh
      · simp only [ite_eq_right hk]
        have hh : A k≤(P+Q)*f k := (hA k).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hQ) (hf k))
        exact add_le_add_left hh _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum]
      apply add_le_add_left
      refine (mul_le_mul_of_nonneg_left (effective_duplicate_nonempty_finite_factor hX hhalf n)
        (add_nonneg hP hQ)).trans_eq ?_
      ring

#print axioms effective_mixed_duplicate_partition_sum
end
end JSP960.TrueFourCycle

