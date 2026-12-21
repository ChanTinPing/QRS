module

public import SATNullWeight
@[expose] public section

namespace Response.SATSign
open Finset

/-! Beyond count 1200 the harmonic check uses the full prior first-power
budget instead of a finite table. -/

/-- The strict harmonic row bound in the unbounded count tail. -/
theorem nullHarmonic_tail_row {N : ℕ} (hN : 1200 < N) (η W M : ℕ → ℝ) {L₂ L₃ : ℝ}
    (h₂ : 0.014 ≤ L₂) (h₃ : 0.069 ≤ L₃)
    (hη₀ : ∀ t ∈ range (N-1), 0 ≤ η t) (hη₁ : ∀ t ∈ range (N-1), η t ≤ 3/(N:ℝ))
    (hη : ∑ t ∈ range (N-1), η t = 1)
    (hM₀ : ∀ t ∈ range (N-1), 2 ≤ t → 0 ≤ M t)
    (hM : (∑ t ∈ range (N-1), if t < 2 then 0 else M t) ≤ 4)
    (hw : ∀ t ∈ range (N-1), 0 ≤ W t)
    (hwU : ∀ t ∈ range (N-1), W t ≤ if t < 2 then 0.0635 else 0.0455)
    (hwM : ∀ t ∈ range (N-1), 2 ≤ t → W t ≤ 0.236*M t+0.000079) :
    (∑ t ∈ range (N-1), η t*(W t-L₂)/(L₃-W t)) < 0 := by
  let S := range (N-1)
  have hN' : (1200:ℝ) ≤ N := by exact_mod_cast hN.le
  have hN₀ : 0 < (N:ℝ) := by linarith only [hN']
  have h₃₀ : 0 < L₃ := by linarith only [h₃]
  have h₂₀ : 0 ≤ L₂ := by linarith only [h₂]
  have hlt : ∀ t ∈ S, W t < L₃ := by
    intro t ht
    have h := hwU t ht
    split_ifs at h <;> linarith only [h, h₃]
  have hd (t : ℕ) (ht : t ∈ S) : 0 < 1-W t/L₃ :=
    sub_pos.mpr ((div_lt_one h₃₀).mpr (hlt t ht))
  have hpre (t : ℕ) (ht : t ∈ S) {cap K : ℝ} (hcap : W t ≤ cap)
      (hc : cap/0.069 ≤ 1-1/K) (hp : 0 < K) : (1-W t/L₃)⁻¹ ≤ K := by
    have h := (div_le_div_of_nonneg_left (hw t ht) (by norm_num : (0:ℝ) < 0.069) h₃).trans
      (div_le_div_of_nonneg_right hcap (by norm_num : (0:ℝ) ≤ 0.069))
    have hI : K⁻¹ ≤ 1-W t/L₃ := by rw [← one_div]; linarith only [h, hc]
    exact (inv_le_comm₀ (hd t ht) hp).2 hI
  have hfrac (t : ℕ) (ht : t ∈ S) :
      η t*W t/(1-W t/L₃) ≤
        (if t < 2 then (3/(N:ℝ))*13*0.0635 else 0)+
          3*0.236*(3/(N:ℝ))*(if t < 2 then 0 else M t)+3*0.000079*η t := by
    by_cases h : t < 2
    · have hU := hwU t ht
      rw [ite_eq_left h] at hU
      have hR := hpre t ht hU (K:=13) (by norm_num) (by norm_num)
      rw [ite_eq_left h, ite_eq_left h, mul_zero, add_zero, div_eq_mul_inv]
      refine (mul_le_mul_of_nonneg_left hR (mul_nonneg (hη₀ t ht) (hw t ht))).trans ?_
      have hW := mul_le_mul (hη₁ t ht) hU (hw t ht) (div_nonneg (by norm_num) hN₀.le)
      nlinarith only [mul_le_mul_of_nonneg_right hW (by norm_num : (0:ℝ) ≤ 13), hη₀ t ht]
    · have hU := hwU t ht
      rw [ite_eq_right h] at hU
      have hR := hpre t ht hU (K:=3) (by norm_num) (by norm_num)
      rw [ite_eq_right h, ite_eq_right h, zero_add, div_eq_mul_inv]
      refine (mul_le_mul_of_nonneg_left hR (mul_nonneg (hη₀ t ht) (hw t ht))).trans ?_
      have hW := mul_le_mul_of_nonneg_left (hwM t ht (by omega)) (hη₀ t ht)
      have hA := mul_le_mul_of_nonneg_right (hη₁ t ht) (hM₀ t ht (by omega))
      nlinarith only [hW, hA]
  have hh (q : ℝ) : (∑ t ∈ S, if t < 2 then q else 0) = 2*q := by
    unfold S
    rw [show N-1=2+(N-3) by omega, sum_range_add]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    have ht (i : ℕ) : ¬2+i < 2 := by omega
    simp only [ht, ite_false, sum_const_zero]
    norm_num
    ring
  have hT := sum_le_sum (s:=S) hfrac
  rw [sum_add_distrib, sum_add_distrib, hh, ← mul_sum, ← mul_sum, hη] at hT
  have hMt := mul_le_mul_of_nonneg_left hM (show 0 ≤ 3*0.236*(3/(N:ℝ)) by positivity)
  have hScale : 3/(N:ℝ) ≤ 3/1200 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN'
  have hBill : (∑ t ∈ S, η t*W t/(1-W t/L₃)) < 0.014 := by linarith only [hT, hMt, hScale]
  have hBase : 1 ≤ ∑ t∈S, η t/(1-W t/L₃) := by
    calc
      1 = ∑ t∈S, η t := hη.symm
      _ ≤ _ := sum_le_sum fun t ht=>(le_div_iff₀ (hd t ht)).mpr
        (mul_le_of_le_one_right (hη₀ t ht) (sub_le_self _ (div_nonneg (hw t ht) h₃₀.le)))
  have hEq : L₃*(∑ t∈S, η t*(W t-L₂)/(L₃-W t)) =
      (∑ t∈S, η t*W t/(1-W t/L₃))-L₂*(∑ t∈S, η t/(1-W t/L₃)) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro t ht
    field_simp [h₃₀.ne', (hd t ht).ne', (sub_pos.mpr (hlt t ht)).ne']
  have hP := mul_le_mul_of_nonneg_left hBase h₂₀
  have hneg : L₃*(∑ t∈S, η t*(W t-L₂)/(L₃-W t)) < 0 := by
    linarith only [hEq, hBill, hP, h₂]
  by_contra! hNN
  exact (not_lt_of_ge (mul_nonneg h₃₀.le hNN)) hneg

end Response.SATSign
