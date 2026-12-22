module

-- Unverified source: quantitative reference gate bounds on the physical clock.
public import TrueFourCycleRawProxyNativeDifference
public import TrueFourCycleRawProxyPhysicalRate
@[expose] public section

/-! This uses the same proxy returned by the signed calibration
theorem. No second solution, uniqueness claim, or assumption about
true survival relative to Q is needed. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter intervalIntegral
open scoped Topology BigOperators Interval Classical
noncomputable section

theorem raw_proxy_ref_mixed_primitive_continuousOn {E T : Type*}
    (Ψ : ℝ → ℝ → E → T → ℝ) (e : E) (q : T)
    (h : Continuous (fun z : ℝ×ℝ => Ψ z.1 z.2 e q)) :
    ContinuousOn (fun t => rawProxyRefMixedPrimitive Ψ t e q) (Icc (0 : ℝ) 1) := by
  let F : ℝ×ℝ → ℝ := fun z => Ψ z.1 z.2 e q
  have H := raw_proxy_moving_integral_continuous F h.continuousOn
  exact H.continuousOn.congr (fun t ht => (raw_proxy_moving_integral_eq F ht).symm)

theorem raw_proxy_ref_neutral_primitive_bound {E T : Type*}
    (C : ℝ → E → T → ℝ) (e : E) (q : T) {B t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hc : ContinuousOn (fun s => C s e q) (Icc 0 1))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, |C s e q| ≤ B) :
    |rawProxyRefNeutralPrimitive C t e q| ≤ t * B := by
  have hS : Icc (0 : ℝ) t ⊆ Icc 0 1 := fun _ hs => ⟨hs.1,hs.2.trans ht.2⟩
  have hi : IntervalIntegrable (fun s => C s e q) volume 0 t :=
    (hc.mono hS).intervalIntegrable_of_Icc ht.1
  have hB : IntervalIntegrable (fun _ : ℝ => B) volume 0 t := intervalIntegrable_const
  unfold rawProxyRefNeutralPrimitive
  refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
  exact (intervalIntegral.integral_mono_on ht.1 hi.abs hB (fun s hs => h s (hS hs))).trans_eq (by
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul])


theorem raw_proxy_physical_profile_eq_reference {D t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    rawProxyPhysicalProfile D t=effectiveLinkPhysicalProfile D t := by
  unfold rawProxyPhysicalProfile effectiveLinkPhysicalProfile
  rw [raw_proxy_unit_clip_eq ht,one_div]

theorem raw_proxy_neutral_cap_reference_square {D t c : ℝ} (hD : 1≤D)
    (ht : t∈Icc (0:ℝ) 1) (hc : |c|≤D⁻¹) :
    |c|≤3*(rawProxyPhysicalProfile D t)^2 := by
  have hD₀ : 0<D := zero_lt_one.trans_le hD
  have hT : 0<1+2*D*t := by nlinarith only [mul_nonneg hD₀.le ht.1]
  have hDT : 1+2*D*t≤3*D := by
    nlinarith only [mul_le_mul_of_nonneg_left ht.2 hD₀.le,hD]
  rw [raw_proxy_physical_profile_square hD₀.le ht]
  refine hc.trans ?_
  rw [←one_div D,←div_eq_mul_inv]
  exact (div_le_div_iff₀ hD₀ hT).mpr (by linarith only [hDT])

theorem raw_proxy_phase_ge_one_of_eight {D : ℝ} (hD : 8≤D) :
    1≤rawProxyPhysicalPhase D := by
  have he : Real.exp (2:ℝ)≤9 := by
    rw [show (2:ℝ)=(2:ℕ)*(1:ℝ) by norm_num,Real.exp_natCast_mul]
    exact (pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_d9.le 2).trans (by norm_num)
  have h : Real.exp (2:ℝ)≤1+2*D := he.trans (by linarith only [hD])
  have h' := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at h'
  unfold rawProxyPhysicalPhase
  linarith only [h']

theorem native_raw_proxy_reference_omitted_continuousOn (n : ℕ) (h : PrefixTrace (lowerCommonSteps n))
    (x : ℝ→RawProxyState n h) (hX : ContinuousOn x (Icc (0:ℝ) 1))
    (hΨ : ∀ e j,Continuous (fun z : ℝ×ℝ=>rawProxyRefΨ n h z.1 z.2 e j))
    (hC : ∀ e j,Continuous (fun t=>rawProxyRefC n h t e j))
    (hDen : ∀ t∈Icc (0:ℝ) 1,∀ e j,
      (1:ℝ)/2≤1-(x t).2 e j-rawProxyRefNeutralPrimitive (rawProxyRefC n h) t e j) :
    ∀ e j,ContinuousOn (fun t=>rawProxyRefO n h x t e j) (Icc (0:ℝ) 1) := by
  intro e j
  have hR : ContinuousOn (fun t=>(x t).1 e) (Icc (0:ℝ) 1) :=
    (continuous_apply e).comp_continuousOn hX.fst
  have hJ : ContinuousOn (fun t=>(x t).2 e j) (Icc (0:ℝ) 1) :=
    (continuous_apply j).comp_continuousOn ((continuous_apply e).comp_continuousOn hX.snd)
  have hP := raw_proxy_ref_mixed_primitive_continuousOn (rawProxyRefΨ n h) e j (hΨ e j)
  have hK : ContinuousOn (fun t=>rawProxyRefNeutralPrimitive (rawProxyRefC n h) t e j) (Icc (0:ℝ) 1) :=
    raw_proxy_ref_mixed_primitive_continuousOn (fun _ s=>rawProxyRefC n h s) e j
      ((hC e j).comp continuous_snd)
  exact (hR.add hP).div ((continuousOn_const.sub hJ).sub hK)
    (fun t ht=>ne_of_gt ((show 0<(1:ℝ)/2 by norm_num).trans_le (hDen t ht e j)))

theorem native_raw_proxy_reference_J_bound (n : ℕ) (h : PrefixTrace (lowerCommonSteps n))
    (x : ℝ→RawProxyState n h) {D : ℝ} (hD : 8≤D)
    (h0 : x 0=(fun _=>1,fun _ _=>0))
    (hX : ContinuousOn x (Icc (0:ℝ) 1))
    (hO : ∀ a j,ContinuousOn (fun t=>rawProxyRefO n h x t a j) (Icc (0:ℝ) 1))
    (hC : ∀ a j,Continuous (fun t=>rawProxyRefC n h t a j))
    (hDiff : ∀ t∈Ioo (0:ℝ) 1,HasDerivAt x (rawProxyRefField n h t (x t)) t)
    (hOCap : ∀ t∈Icc (0:ℝ) 1,∀ a j,rawProxyRefO n h x t a j∈Icc 0 (2*rawProxyPhysicalProfile D t))
    (hCCap : ∀ t∈Icc (0:ℝ) 1,∀ a j,|rawProxyRefC n h t a j|≤D⁻¹)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (j : RawProxyFace n h) (i : Fin 3) :
    |rawProxyRefJ n h x t j i|≤5*(rawProxyPhysicalPhase D/D) := by
  let f := rawProxyRefIncidence n h j
  let e := f i
  let O (t : ℝ) (k : Fin 3) := rawProxyRefO n h x t (f k) j
  let Q := rawProxyPhysicalProfile D
  let b := rawProxyPhysicalPhase D/D
  have hD₀ : 0<D := by linarith only [hD]
  have hQ := raw_proxy_physical_profile_continuous hD₀.le
  have hCInt : |rawProxyRefNeutralPrimitive (rawProxyRefC n h) t e j|≤t*D⁻¹ :=
    raw_proxy_ref_neutral_primitive_bound (rawProxyRefC n h) e j ht (hC e j).continuousOn
      (fun s hs=>hCCap s hs e j)
  have hCapK : |rawProxyRefNeutralPrimitive (rawProxyRefC n h) t e j|≤b := by
    have hS := raw_proxy_phase_ge_one_of_eight hD
    have h₁ := mul_le_mul_of_nonneg_right (ht.2.trans hS) (inv_nonneg.mpr hD₀.le)
    exact hCInt.trans (by simpa only [b,div_eq_mul_inv] using h₁)
  have hH := native_raw_proxy_reference_history_integral n h x j i h0 hX hO hDiff ht
  have hJint : (x t).2 e j=∫ s in (0:ℝ)..t,O s (nativeNeutralRootPerm i)*O s (nativeNeutralRootPerm.symm i) := hH
  let H (s : ℝ) := O s (nativeNeutralRootPerm i)*O s (nativeNeutralRootPerm.symm i)
  have hDomain : Icc (0:ℝ) t⊆Icc 0 1 := fun _ hs=>⟨hs.1,hs.2.trans ht.2⟩
  have hHc : ContinuousOn H (Icc (0:ℝ) 1) := (hO _ _).mul (hO _ _)
  have hNon : 0≤(x t).2 e j := by
    rw [hJint]
    exact intervalIntegral.integral_nonneg ht.1 (fun s hs=>
      mul_nonneg (hOCap s (hDomain hs) _ _).1 (hOCap s (hDomain hs) _ _).1)
  have hBound : (x t).2 e j≤4*rawProxyPrimitive (fun s=>Q s^2) t := by
    rw [hJint]
    unfold rawProxyPrimitive
    rw [←intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht.1 ((hHc.mono hDomain).intervalIntegrable_of_Icc ht.1)
      ((continuous_const.mul (hQ.pow 2)).intervalIntegrable 0 t) (fun s hs=>by
        have hA := hOCap s (hDomain hs) (f (nativeNeutralRootPerm i)) j
        have hB := hOCap s (hDomain hs) (f (nativeNeutralRootPerm.symm i)) j
        exact (mul_le_mul hA.2 hB.2 hB.1 (mul_nonneg (by norm_num : (0:ℝ)≤2) (raw_proxy_physical_profile_unit hD₀.le s).1)).trans_eq (by ring))
  have hJfour : (x t).2 e j≤4*b := by
    have hMono := raw_proxy_primitive_mono (fun s=>Q s^2) (hQ.pow 2)
      (fun _ _=>sq_nonneg _) ht ⟨zero_le_one,le_rfl⟩ ht.2
    have hI := raw_proxy_physical_profile_integral hD₀.le (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    have hB : rawProxyPrimitive (fun s=>Q s^2) 1=b := by
      unfold b rawProxyPhysicalPhase
      apply (eq_div_iff hD₀.ne').mpr
      simpa only [Q,mul_one,one_mul,mul_comm] using hI
    exact hBound.trans (mul_le_mul_of_nonneg_left (hMono.trans_eq hB) (by norm_num))
  unfold rawProxyRefJ
  change |(x t).2 e j+rawProxyRefNeutralPrimitive (rawProxyRefC n h) t e j|≤5*b
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg hNon]
  linarith only [hCapK,hJfour]

#print axioms native_raw_proxy_reference_J_bound
end
end JSP960.TrueFourCycle
