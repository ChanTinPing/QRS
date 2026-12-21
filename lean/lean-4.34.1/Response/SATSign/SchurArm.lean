module

public import Response.SATSign.SchurSound
@[expose] public section

namespace Response.SATSign.Schur
open Finset MeasureTheory Response.ER

noncomputable def trueZ (rate : ℝ) (ρ : Law) (k : Fin 11) : ℝ :=
  rate*(lawMoment ρ (k.val+1))^2

theorem arm_exponent_exact (rate : ℝ) (ρ : Law) (j : Fin 12) :
    rate*(pairMoment ρ j-1) = trueExponent (trueZ rate ρ) j := by
  rw [pairMoment_formula,sum_range_succ',trueExponent]
  have h0 : lawMoment ρ 0 = 1 := by simp [lawMoment]
  simp only [h0,pow_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,one_pow,add_sub_cancel_right,trueZ,datum,Rat.cast_mul,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,
    Rat.cast_natCast,mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (-1:ℝ)^(k+1) *
    (j.val.choose (k+1):ℝ) * (rate*(lawMoment ρ (k+1))^2))]
  rw [← sum_subset (range_mono (show j.val≤11 from Nat.le_of_lt_succ j.isLt))]
  · apply sum_congr rfl
    intro k _
    ring
  · intro k _ hk
    have hkj : j.val < k+1 := by simpa [mem_range] using hk
    simp [Nat.choose_eq_zero_of_lt hkj]

/-- Kernel-certified interval for the actual law of the Poisson survival arm.
The orbit premise is solely a box on eleven prior moment coordinates. -/
theorem armBern_sound (a : ℕ) (val : ℕ → ℤ) (shift : ℕ)
    {rate : ℝ} (ρ : Law) (hrate : 0 ≤ rate) (hs : a+shift < 12)
    (hz : ∀ k : Fin 11, |trueZ rate ρ k-(midAt k:ℝ)| ≤ (radAt k:ℝ)) :
    (bern a val shift).1 ≤
      (∫ x, (bernPolynomial a val shift).eval x.val ∂(Response.SAT.armPrior rate ρ).toMeasure) ∧
    (∫ x, (bernPolynomial a val shift).eval x.val ∂(Response.SAT.armPrior rate ρ).toMeasure) ≤
      (bern a val shift).2 := by
  rw [integral_bern ρ hrate a val shift hs,← Fin.sum_univ_eq_sum_range]
  simp_rw [arm_exponent_exact]
  let v := fun k : Fin 11 => trueZ rate ρ k-(midAt k:ℝ)
  have h := bern_sound a val shift v hz
  dsimp only at h
  have hshape : (fun k : Fin 11 => (midAt k:ℝ)+v k) = trueZ rate ρ := by
    funext k
    dsimp [v]
    ring
  rw [hshape] at h
  exact h

end Response.SATSign.Schur
