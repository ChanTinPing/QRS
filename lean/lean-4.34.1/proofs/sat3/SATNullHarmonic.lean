module

public import SATMixedMomentEnvelope
@[expose] public section

/-! A harmonic row check implies the diagonal comparison for the null-end test. -/

namespace Response.SATSign
open Finset

/-- A signed harmonic row bound controls the rank-one term after paying
the available diagonal difference. -/
theorem nullHarmonic_rank_one {I : Type*} (S : Finset I) (w e x : I → ℝ) {L₂ L₃ : ℝ}
    (h₂ : 0 < L₂) (h₃ : 0 < L₃) (hw₀ : ∀ i ∈ S, 0 < w i) (hw₁ : ∀ i ∈ S, w i < L₃)
    (he : ∑ i ∈ S, (e i)^2 = 1)
    (harmonic : (∑ i ∈ S, (e i)^2*(w i-L₂)/(L₃-w i)) ≤ 0) :
    (∑ i ∈ S, (x i)^2)/L₃+(L₂⁻¹-L₃⁻¹)*(∑ i ∈ S, e i*x i)^2 ≤
      ∑ i ∈ S, (x i)^2/w i := by
  let c := L₂⁻¹-L₃⁻¹
  let z (i : I) := (w i)⁻¹-L₃⁻¹
  have hz (i : I) (hi : i ∈ S) : 0 < z i := sub_pos.mpr ((inv_lt_inv₀ h₃ (hw₀ i hi)).2 (hw₁ i hi))
  have hD : (∑ i∈S, (x i)^2)/L₃+(∑ i∈S, z i*(x i)^2) = ∑ i∈S, (x i)^2/w i := by
    rw [div_eq_mul_inv, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _=>by unfold z; rw [div_eq_mul_inv]; ring
  rw [← hD]
  apply add_le_add_right
  change c*(∑ i ∈ S, e i*x i)^2 ≤ _
  by_cases hc : 0 ≤ c
  · have hb (i : I) (hi : i ∈ S) : c*((e i)^2/z i) =
        (e i)^2+(L₃/L₂)*((e i)^2*(w i-L₂)/(L₃-w i)) := by
      have h₄ : 0 < L₃-w i := sub_pos.mpr (hw₁ i hi)
      have hEq : z i = (L₃-w i)/(w i*L₃) := by
        unfold z
        field_simp [(hw₀ i hi).ne', h₃.ne']
      rw [hEq]
      unfold c
      field_simp [h₂.ne', h₃.ne', h₄.ne', (hw₀ i hi).ne']
      ring
    have hC : c*(∑ i∈S, (e i)^2/z i) ≤ 1 := by
      rw [mul_sum, sum_congr rfl hb, sum_add_distrib, ← mul_sum, he]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (div_nonneg h₃.le h₂.le) harmonic)
    have hY : (∑ i ∈ S, e i*x i)^2 ≤
        (∑ i ∈ S, (e i)^2/z i)*(∑ i ∈ S, z i*(x i)^2) := by
      have h := sum_mul_sq_le_sq_mul_sq S (fun i => e i/Real.sqrt (z i)) (fun i => Real.sqrt (z i)*x i)
      have he₁ : (∑ i∈S, e i/Real.sqrt (z i)*(Real.sqrt (z i)*x i)) = ∑ i∈S, e i*x i := by
        apply sum_congr rfl
        intro i hi
        rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hz i hi)).ne']
      have he₂ : (∑ i∈S, (e i/Real.sqrt (z i))^2) = ∑ i∈S, (e i)^2/z i := by
        exact sum_congr rfl fun i hi=>by rw [div_pow, Real.sq_sqrt (hz i hi).le]
      have he₃ : (∑ i∈S, (Real.sqrt (z i)*x i)^2) = ∑ i∈S, z i*(x i)^2 := by
        exact sum_congr rfl fun i hi=>by rw [mul_pow, Real.sq_sqrt (hz i hi).le]
      rwa [he₁, he₂, he₃] at h
    have hQ : 0 ≤ ∑ i∈S, z i*(x i)^2 := sum_nonneg fun i hi=>mul_nonneg (hz i hi).le (sq_nonneg _)
    calc
      _ ≤ c*((∑ i∈S, (e i)^2/z i)*(∑ i∈S, z i*(x i)^2)) := mul_le_mul_of_nonneg_left hY hc
      _ = (c*(∑ i∈S, (e i)^2/z i))*(∑ i∈S, z i*(x i)^2) := by ring
      _ ≤ _ := mul_le_of_le_one_left hQ hC
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) (sq_nonneg _)).trans
      (sum_nonneg fun i hi=>mul_nonneg (hz i hi).le (sq_nonneg _))

end Response.SATSign
