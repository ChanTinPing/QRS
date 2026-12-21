module

public import TrueFourCycleFreshShortBackwardsSeenState
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section

/-- Retaining the first illegal position in the roster does not
introduce a second inverse-width loss or an independent event.
Every position is charged under the actual common simplex weight. -/
theorem off_fresh_short_forbidden_time_payment
    (bad : ℕ→ℕ→ℝ) (K : ℕ) (M h δ S s : ℝ)
    (hM : 0≤M) (hh : 0<h) (hδ : 0≤δ) (hs : 0≤s ∧ s≤S)
    (hSmall : 2*δ*S≤1)
    (hBad : ∀ k≤K,∀ j<k,bad k j≤(2*M/h)*(2*(1+δ))^(k-1)) :
    (∑ k∈Finset.range (K+1),(s^k/(k.factorial:ℝ))*
      (∑ j∈Finset.range k,bad k j)) ≤
      (M/h)*((2*(1+δ)*s)*Real.exp 1*Real.exp (2*s)) := by
  let B := 2*(1+δ)
  have hB : 2≤B := by dsimp [B]; linarith
  have hMono (k : ℕ) (hk : k≤K) :
      (∑ j∈Finset.range k,bad k j)≤(M/h)*((k:ℝ)*B^k) := by
    cases k with
    | zero => simp
    | succ k =>
      calc
        _ ≤ ∑ j∈Finset.range (k+1),(2*M/h)*B^k := by
          apply Finset.sum_le_sum
          intro j hj
          exact hBad (k+1) hk j (Finset.mem_range.mp hj)
        _ = (M/h)*((k+1:ℕ):ℝ)*(2*B^k) := by
          simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
          ring
        _ ≤ (M/h)*((k+1:ℕ):ℝ)*(B*B^k) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB (by positivity)) (by positivity)
        _ = _ := by rw [pow_succ']; ring
  calc
    _ ≤ ∑ k∈Finset.range (K+1),
        (s^k/(k.factorial:ℝ))*((M/h)*((k:ℝ)*B^k)) := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (hMono k (by
        have := Finset.mem_range.mp hk
        omega)) (div_nonneg (pow_nonneg hs.1 _) (by positivity))
    _ = (M/h)*(∑ k∈Finset.range (K+1),(k:ℝ)*(B*s)^k/(k.factorial:ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_pow B s]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (off_fresh_short_marked_row_absolute_envelope hs hδ hSmall K) (by positivity)

end
end JSP960.TrueFourCycle
