module

public import TrueFourCycleEffectiveSignedResourceProxyTetraTimeBills
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral
open scoped Interval
noncomputable section

def effectiveProxyTetraRival1 (P R : ℝ→ℝ) (u : ℝ) : ℝ :=
  ∫ v in (0:ℝ)..u,R v*P v

def effectiveProxyTetraRival2 (P R S : ℝ→ℝ) (u : ℝ) : ℝ :=
  ∫ v in (0:ℝ)..u, ∫ w in (0:ℝ)..u,R v*S w*P (max v w)

/-- Exact three-life same-spoke competition. The double term is between
the product of the margins and their minimum. Hence the no-rival
bracket is in [0,1], and its deficit costs at most the two first rivals. -/
theorem effective_proxy_tetra_rival_bracket (P R S : ℝ→ℝ) {u : ℝ} (hu : u∈Icc (0:ℝ) 1)
    (hPc : Continuous P) (hRc : Continuous R) (hSc : Continuous S)
    (hP : ∀ v∈Icc 0 u,P v∈Icc (0:ℝ) 1)
    (hR : ∀ v∈Icc 0 u,R v∈Icc (0:ℝ) 1)
    (hS : ∀ v∈Icc 0 u,S v∈Icc (0:ℝ) 1)
    (hMon : AntitoneOn P (Icc 0 u)) :
    let I := effectiveProxyTetraRival1 P R u
    let J := effectiveProxyTetraRival1 P S u
    let K := effectiveProxyTetraRival2 P R S u
    0≤I ∧ I≤1 ∧ 0≤J ∧ J≤1 ∧ I*J≤K ∧ K≤I ∧
      0≤1-I-J+K ∧ 1-I-J+K≤1 ∧ 1-(1-I-J+K)≤I+J := by
  intro I J K
  have hI₁ : 0≤I := intervalIntegral.integral_nonneg hu.1
    (fun v hv=>mul_nonneg (hR v hv).1 (hP v hv).1)
  have hJ₁ : 0≤J := intervalIntegral.integral_nonneg hu.1
    (fun v hv=>mul_nonneg (hS v hv).1 (hP v hv).1)
  have hI₂ : I≤1 := by
    refine (intervalIntegral.integral_mono_on hu.1 ((hRc.mul hPc).intervalIntegrable _ _)
      (_root_.intervalIntegrable_const (c:=(1:ℝ)))
      (fun v hv => (mul_le_of_le_one_left (hP v hv).1 (hR v hv).2).trans (hP v hv).2)).trans ?_
    simpa [intervalIntegral.integral_const] using hu.2
  have hJ₂ : J≤1 := by
    refine (intervalIntegral.integral_mono_on hu.1 ((hSc.mul hPc).intervalIntegrable _ _)
      (_root_.intervalIntegrable_const (c:=(1:ℝ)))
      (fun v hv => (mul_le_of_le_one_left (hP v hv).1 (hS v hv).2).trans (hP v hv).2)).trans ?_
    simpa [intervalIntegral.integral_const] using hu.2
  let A := fun (v w : ℝ)=>R v*S w*P (max v w)
  have hAc : Continuous (Function.uncurry A) := by
    unfold A Function.uncurry
    exact ((hRc.comp continuous_fst).mul (hSc.comp continuous_snd)).mul (hPc.comp (continuous_fst.max continuous_snd))
  have hA1 (v : ℝ) : Continuous (A v) := hAc.comp (continuous_const.prodMk continuous_id)
  have hA2 : Continuous (fun v=>∫ w in (0:ℝ)..u,A v w) := by
    have H := continuous_parametric_integral_of_continuous (μ:=volume) hAc
      (isCompact_Icc : IsCompact (Icc (0:ℝ) u))
    simpa only [Function.uncurry_apply_pair, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hu.1] using H
  have hLo : I*J≤K := by
    unfold I effectiveProxyTetraRival1 K effectiveProxyTetraRival2
    rw [←intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_mono_on hu.1 (((hRc.mul hPc).mul continuous_const).intervalIntegrable _ _) (hA2.intervalIntegrable _ _)
    intro v hv
    have h2 : (R v*P v)*(∫ w in (0:ℝ)..u,S w*P w)=
        ∫ w in (0:ℝ)..u,(R v*P v)*(S w*P w) := by rw [intervalIntegral.integral_const_mul]
    change (R v*P v)*(∫ w in (0:ℝ)..u,S w*P w) ≤ _
    rw [h2]
    apply intervalIntegral.integral_mono_on hu.1 ((continuous_const.mul (hSc.mul hPc)).intervalIntegrable _ _) ((hA1 v).intervalIntegrable _ _)
    intro w hw
    change (R v * P v) * (S w * P w) ≤ A v w
    have hPW : P v*P w≤P (max v w) := by
      rcases le_total v w with h|h
      · rw [max_eq_right h]
        exact mul_le_of_le_one_left (hP w hw).1 (hP v hv).2
      · rw [max_eq_left h]
        exact mul_le_of_le_one_right (hP v hv).1 (hP w hw).2
    refine ((mul_le_mul_of_nonneg_left hPW (mul_nonneg (hR v hv).1 (hS w hw).1))).trans_eq' (by ring)
  have hHi : K≤I := by
    unfold I effectiveProxyTetraRival1 K effectiveProxyTetraRival2
    apply intervalIntegral.integral_mono_on hu.1 (hA2.intervalIntegrable _ _) ((hRc.mul hPc).intervalIntegrable _ _)
    intro v hv
    have H : (∫ w in (0:ℝ)..u,A v w)≤u*(R v*P v) := by
      refine (intervalIntegral.integral_mono_on hu.1 ((hA1 v).intervalIntegrable _ _)
        (_root_.intervalIntegrable_const (c:=R v*P v)) (fun w hw=>?_)).trans_eq ?_
      · have hP' := hMon hv ⟨le_max_of_le_left hv.1,max_le hv.2 hw.2⟩ (le_max_left _ _)
        exact (mul_le_mul_of_nonneg_left hP' (mul_nonneg (hR v hv).1 (hS w hw).1)).trans (by
          rw [mul_assoc (R v)]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hP v hv).1 (hS w hw).2) (hR v hv).1)
      · simp [intervalIntegral.integral_const]; ring
    exact H.trans (mul_le_of_le_one_left (mul_nonneg (hR v hv).1 (hP v hv).1) hu.2)
  exact ⟨hI₁,hI₂,hJ₁,hJ₂,hLo,hHi,by nlinarith only [hLo,mul_nonneg (sub_nonneg.mpr hI₂) (sub_nonneg.mpr hJ₂)],
    by linarith only [hHi,hJ₁],by nlinarith only [hLo,mul_nonneg hI₁ hJ₁]⟩

#print axioms effective_proxy_tetra_rival_bracket
end
end JSP960.TrueFourCycle
