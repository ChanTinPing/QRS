module

public import TrueFourCycleDepthStrength
public import BookJointSurvivalIntegerWidth
@[expose] public section

/-! At the shared real integer cut, the raw depth tail beats even
multiplication by the complete family of short declared effective
cores. The fixed width exponent is far larger than the real row
exponent, so this is not inferred from a bare geometric cutoff. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookJointSurvival.Timeline Filter
open scoped Topology

theorem eventually_shared_c4_raw_tail_after_core_count
    {C A P : ℝ} (hC : 0 ≤ C) {K : ℕ} (hK : K ≤ 10000) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ,
      (n:ℝ)^sharedUpperTheta / 10 ≤ (d:ℝ) →
      (n:ℝ)^P * (C*lowerCommonD n)^(K*d) *
        ((C*lowerCommonD n)^d/(d.factorial:ℝ)) ≤ (n:ℝ)^(-A) := by
  let β : ℝ := 1/100000000
  let γ : ℝ := 1/4000
  have hTheta : 0 < sharedUpperTheta := by norm_num [sharedUpperTheta]
  have hAbs := eventual_const_rpow_absorption (c := 4*C) (a:=2*sharedCutEta) (b:=β)
    (by norm_num [β,sharedCutEta])
  have hRaw := eventual_const_rpow_absorption (c := 30) (a:=β+γ) (b:=sharedUpperTheta)
    (by norm_num [β,γ,sharedUpperTheta])
  have hFar := ((tendsto_rpow_atTop hTheta).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).eventually_ge_atTop
      (100000*(|A|+|P|+1))
  filter_upwards [eventually_ge_atTop (12:ℕ),hAbs,hRaw,hFar] with n hn hAbsN hRawN hFarN
  intro d hd
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have hdP : (0:ℝ) < d := (by positivity : 0 < (n:ℝ)^sharedUpperTheta/10).trans_le hd
  have hdN : 0 < d := by exact_mod_cast hdP
  have hη₀ : 0 ≤ sharedCutEta := sharedCutEta_lower_admissible.1.le
  have hη₁ : sharedCutEta ≤ 1/2 := by norm_num [sharedCutEta]
  obtain ⟨_,_,hD₀,hD₁⟩ := integer_cut_polynomial_corridor hη₀ hη₁ hn
  have hDpos : 0 ≤ lowerCommonD n :=
    (Real.rpow_nonneg hn0.le _).trans hD₀
  have hD : lowerCommonD n ≤ 4*(n:ℝ)^(2*sharedCutEta) := by
    rw [← Real.rpow_mul_natCast hn0.le,show sharedCutEta*(2:ℕ)=2*sharedCutEta by push_cast; ring] at hD₁
    exact hD₁
  have hB : C*lowerCommonD n ≤ (n:ℝ)^β := by
    exact ((mul_le_mul_of_nonneg_left hD hC).trans_eq (by ring)).trans hAbsN
  have hFirst : 3*(C*lowerCommonD n)*(n:ℝ)^γ ≤ (d:ℝ) := by
    have hMul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 3))
      (Real.rpow_nonneg hn0.le γ)
    have hRes : 3*(n:ℝ)^β*(n:ℝ)^γ ≤ (n:ℝ)^sharedUpperTheta/10 := by
      rw [mul_assoc,←Real.rpow_add hn0]
      apply (le_div_iff₀ (by norm_num : (0:ℝ) < 10)).mpr
      convert hRawN using 1
      ring
    exact hMul.trans (hRes.trans hd)
  have hKR : (K:ℝ) ≤ 10000 := by exact_mod_cast hK
  have hMargin : (1/10000:ℝ) ≤ γ-(K:ℝ)*β := by
    norm_num [γ,β]
    linarith
  have hFarN' : 100000*(|A|+|P|+1) ≤ (n:ℝ)^sharedUpperTheta := hFarN
  have hBala : A+P ≤ (γ-(K:ℝ)*β)*(d:ℝ) := by
    have hMul := mul_le_mul_of_nonneg_right hMargin hdP.le
    apply le_trans _ hMul
    have hDD := (div_le_iff₀ (by norm_num : (0:ℝ) < 10)).mp hd
    have hdBound : 100000*(|A|+|P|+1) ≤ (d:ℝ)*10 := hFarN'.trans hDD
    have hScore : A+P ≤ |A|+|P|+1 := by linarith [le_abs_self A,le_abs_self P]
    have hScaled := mul_le_mul_of_nonneg_right hScore (show 0 ≤ (100000:ℝ) by norm_num)
    linarith only [hScaled,hdBound]
  have hUse := raw_tail_pays_effective_multiplicity hn1 (mul_nonneg hC hDpos) hdN hFirst hBala
  apply le_trans _ hUse
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hC hDpos) hB _) (Real.rpow_nonneg hn0.le _)) (by positivity)

end JSP960.TrueFourCycle
