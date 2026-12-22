module

public import TrueFourCycleActualIndependentTwoLegPrice
public import TrueFourCycleNativePrefixGramRank
public import TrueFourCycleNativeTerminalRate
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookPrivateCavity
open scoped Topology
noncomputable section

theorem physical_C4_two_leg_budget {v C ε : ℝ}
    (_hv : 0<v) (hvSafe : v≤canonicalBFLGamma/10000) (hC : 0≤C) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ L₁ L₂ : ℝ,
      L₁≤(n:ℝ)^(1/1000+7/8:ℝ) → L₂≤4455*(n:ℝ)^(1+4*v) →
      60000*lowerCommonD n*Real.sqrt n*L₁+
        24000*Real.sqrt n*(1/Real.sqrt (lowerCommonD n)+C*nativePrefixCenterRadius n)*L₂≤
        ε*(n:ℝ)^(3/2:ℝ) := by
  let b := terminalUniformDegreeExponent/2
  let s₁ := (1:ℝ)-2*sharedCutEta-(1/1000+7/8)
  let s₂ := sharedCutEta-4*v
  let s₃ := b-4*v
  have hs₁ : 0<s₁ := by norm_num [s₁,sharedCutEta]
  have hs₂ : 0<s₂ := by
    unfold s₂
    norm_num [sharedCutEta,canonicalBFLGamma,canonicalBFLM] at hvSafe ⊢
    linarith
  have hs₃ : 0<s₃ := by
    unfold s₃ b
    norm_num [terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM] at hvSafe ⊢
    linarith
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hA := ((tendsto_rpow_neg_atTop hs₁).comp hCast).const_mul (240000:ℝ)
  have hB := ((tendsto_rpow_neg_atTop hs₂).comp hCast).const_mul (106920000:ℝ)
  have hC₀ := ((tendsto_rpow_neg_atTop hs₃).comp hCast).const_mul (106920000*C)
  have hL := (hA.add hB).add hC₀
  simp only [mul_zero,add_zero] at hL
  filter_upwards [hL.eventually_le_const hε,native_terminal_integer_bounds,
    eventually_ge_atTop (12:ℕ)] with n hLim hBounds hn
  intro L₁ L₂ hL₁ hL₂
  let N := (n:ℝ)
  let D := lowerCommonD n
  have hN : 0<N := by unfold N; exact_mod_cast (show 0<n by omega)
  have hD : 0<D := zero_lt_one.trans_le hBounds.1
  obtain ⟨_,_,hMin,_⟩ := integer_cut_polynomial_corridor
    sharedCutEta_lower_admissible.1.le (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hn
  have hd : 1/Real.sqrt D≤N^(-sharedCutEta) := by
    rw [Real.rpow_neg hN.le,←one_div]
    apply div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hN _)
    apply (sq_le_sq₀ (Real.rpow_nonneg hN.le _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hD.le,←Real.rpow_natCast,←Real.rpow_mul hN.le]
    rw [Nat.cast_ofNat, mul_comm sharedCutEta]
    exact hMin
  have hRaw : 60000*D*Real.sqrt N*L₁≤
      (240000*N^(-s₁))*N^(3/2:ℝ) := by
    refine (mul_le_mul_of_nonneg_left hL₁ (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBounds.2.1 (by norm_num))
        (Real.sqrt_nonneg N)) (by positivity)).trans_eq ?_
    rw [Real.sqrt_eq_rpow]
    calc
      _ = 240000*(N^(2*sharedCutEta)*(N^(1/2:ℝ)*N^(1/1000+7/8:ℝ))) := by ring
      _ = _ := by simp only [mul_assoc,←Real.rpow_add hN]; congr 2; dsimp [s₁]; ring
  have hPrivate : 24000*Real.sqrt N*(1/Real.sqrt D+C*nativePrefixCenterRadius n)*L₂≤
      (106920000*N^(-s₂)+106920000*C*N^(-s₃))*N^(3/2:ℝ) := by
    refine (mul_le_mul_of_nonneg_left hL₂ (by unfold nativePrefixCenterRadius; positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_left hd _) (by positivity)) (by positivity)).trans_eq ?_
    rw [Real.sqrt_eq_rpow]
    change 24000*N^(1/2:ℝ)*(N^(-sharedCutEta)+C*N^(-b))*(4455*N^(1+4*v))=_
    have h₂ : N^(1/2:ℝ)*N^(-sharedCutEta)*N^(1+4*v)=N^(-s₂)*N^(3/2:ℝ) := by
      rw [←Real.rpow_add hN,←Real.rpow_add hN,←Real.rpow_add hN]
      congr 1
      dsimp [s₂]
      ring
    have h₃ : N^(1/2:ℝ)*N^(-b)*N^(1+4*v)=N^(-s₃)*N^(3/2:ℝ) := by
      rw [←Real.rpow_add hN,←Real.rpow_add hN,←Real.rpow_add hN]
      congr 1
      dsimp [s₃]
      ring
    calc
      _ = 106920000*(N^(1/2:ℝ)*N^(-sharedCutEta)*N^(1+4*v))+
          106920000*C*(N^(1/2:ℝ)*N^(-b)*N^(1+4*v)) := by ring
      _ = _ := by rw [h₂,h₃]; ring
  have hTol := mul_le_mul_of_nonneg_right hLim (Real.rpow_nonneg hN.le (3/2:ℝ))
  simp only [Function.comp_apply] at hTol
  exact (add_le_add hRaw hPrivate).trans (by
    convert hTol using 1; ring)

#print axioms physical_C4_two_leg_budget
end
end JSP960.TrueFourCycle
