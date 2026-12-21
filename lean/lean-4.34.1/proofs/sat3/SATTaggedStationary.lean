module

public import SATTaggedCombined
public import SATTaggedRowUse
public import Response.SATSign.FaceHighPressureRows
@[expose] public section

/-! Tagged Gram estimate on the actual stationary arm law. The original
star projection is the one in FaceHighActual. We expose the reference
norm and the adjacent-product budget separately for the tagged cut. -/
noncomputable section
namespace Response.SATSign.Tagged
open MeasureTheory Set Finset
open Response.SAT Response.ER Response.Observation

theorem tag_nonneg {d : ℝ} (hd : 0 ≤ d) (P : ChannelLaw) (j : ℕ) :
    0 ≤ taggedP d P j := by
  have h : 0 ≤ taggedP d P j * normal d P := by
    rw [← tag_mass hd]
    exact integral_nonneg fun x =>
      mul_nonneg x.2.property.1 (pow_nonneg (sub_nonneg.mpr x.2.property.2) _)
  exact nonneg_of_mul_nonneg_left h (normal_pos d P)

theorem raw_eq (d : ℝ) (Γ : ChannelLaw) (j t : ℕ) :
    raw d (pushPair avoid_cont Γ Γ) j t =
    highWarningRow (armPair d Γ).toMeasure highArmPosterior highArmPrior j t := by
  unfold raw
  rw [highWeighted_actual_arm]
  rfl


private noncomputable def starOut (u : Input×Input) : ℝ := (report u.1.2 u.2.2).val


theorem arm_identity {ρ : Law} {Γ : ChannelLaw}
    (hr : Regular ρ) (hΓ : Calibrated ρ Γ) {d : ℝ} (hd : 0≤d)
    (hfix : scalar d ρ=ρ)
    {M : ℝ} (hM : (∫ u, like u*((report u.1.2 u.2.2).val)^2 ∂stars d Γ)=M)
    (J : ℕ) :
    let x := raw d (pushPair avoid_cont Γ Γ)
    let m := ∫ u : UnitInterval,u.val ∂ρ.toMeasure
    HasSum (fun t => x 0 t^2) (1-2*m) ∧
    (∀ j t, 0 ≤ x j t) ∧
    (∀ j t, x j t ≤ x 0 t) ∧
    ∀ N, (∑ t ∈ range N, (x 0 t*x 1 t + x 1 t*x 2 t + x 2 t*x 3 t/2 +
       (∑ i ∈ range J, (x (i+3) t)^2))) ≤ m-M := by
  let ν := (armPair d Γ).toMeasure
  let π := (armPrior d ρ).toMeasure
  let m := ∫ x : UnitInterval,x.val ∂ρ.toMeasure
  have hC := hΓ.arm d
  have hπ : ν.map Prod.fst=π := hC.fst
  have hmap : (ν.prod ν).map (Prod.map Prod.fst Prod.fst)=π.prod π := by
    rw [← Measure.map_prod_map _ _ measurable_fst measurable_fst,hπ]
  have hm1 : (∫ u:Input, (report u.1 u.2).val ∂π.prod π)=m := by
    have he : (scalar d ρ).toMeasure=(π.prod π).map (Function.uncurry report) := rfl
    rw [hfix] at he
    unfold m
    rw [he,integral_map report_meas.aemeasurable continuous_subtypeVal.aestronglyMeasurable]
    rfl
  have hm0 : (∫ u:Input×Input,((1-highArmPrior u.1)*highArmPrior u.2)/(highArmPrior u.1+highArmPrior u.2-highArmPrior u.1*highArmPrior u.2) ∂ν.prod ν)=m := by
    have F : Measurable (fun u:Input=>(report u.1 u.2).val) := measurable_subtypeVal.comp report_meas
    rw [← hmap,integral_map (measurable_fst.prodMap measurable_fst).aemeasurable F.aestronglyMeasurable] at hm1
    exact hm1
  have ha : ∀ᵐ u ∂ν,highArmPrior u∈Ioc (0:ℝ) 1 := by
    have hp := positive_arm hr d
    change ∀ᵐ x : UnitInterval ∂π,0<x.val at hp
    rw [← hπ] at hp
    have he := (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_lt measurable_const measurable_subtypeVal)).mp hp
    exact he.mono fun u hu => ⟨hu,u.1.property.2⟩
  have hA : ∀ᵐ u ∂ν,highArmPosterior u∈Icc (0:ℝ) 1 := Filter.Eventually.of_forall (fun u=>u.2.property)
  have hcal (t : ℕ) : highWarningRow ν highArmPosterior highArmPrior 0 t=highWarningRow ν highArmPrior highArmPrior 0 t := by
    let g := fun x:UnitInterval=>(1-x.val)^t
    have hg : Continuous g := by dsimp [g]; fun_prop
    have hpost := (hC g hg).2
    have hprior := (hC (fun x=>x.val*g x) (continuous_subtypeVal.mul hg)).1
    simp only [highWarningRow,pow_zero,mul_one]
    exact hpost.trans hprior.symm
  have hI (j t : ℕ) : Integrable (fun u=>highArmPosterior u*(1-highArmPosterior u)^j*(1-highArmPrior u)^t) ν :=
    compact_int (by unfold highArmPosterior highArmPrior; fun_prop)
  let v (u : Input×Input) := invValue u.1.1
  have hVint : Integrable v (ν.prod ν) := by
    have h := (armPrior_inv hr hd).1
    change Integrable invValue π at h
    rw [← hπ] at h
    have h' : Integrable (fun u : Input=> invValue u.1) ν := h.comp_measurable measurable_fst
    exact h'.comp_fst (ν:=ν)
  have hAev : ∀ᵐ u ∂ν.prod ν,like u≤v u := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=ν) (ν:=ν)).ae ha] with u hu
    have hw : 0<W (highArmPrior u.1) (highArmPrior u.2) := W_pos hu.1 u.2.1.property.1 u.2.1.property.2
    have hwa : highArmPrior u.1≤W (highArmPrior u.1) (highArmPrior u.2) := by
      rw [balance]
      exact le_add_of_nonneg_right (fires _ _).property.1
    change W (highArmPosterior u.1) (highArmPosterior u.2)/W (highArmPrior u.1) (highArmPrior u.2)≤(highArmPrior u.1)⁻¹
    exact (div_le_div_of_nonneg_right (alive u.1.2 u.2.2).property.2 hw.le).trans
      (by simpa only [one_div] using one_div_le_one_div_of_le hu.1 hwa)
  have hP (k : ℕ) : Integrable (fun u=>like u*(starOut u)^k) (ν.prod ν) := by
    apply Integrable.mono' hVint (show Measurable (fun u=>like u*(starOut u)^k) from
      like_meas.mul (((measurable_subtypeVal.comp report_meas).comp
        (measurable_fst.snd.prodMk measurable_snd.snd)).pow_const _)).aestronglyMeasurable
    filter_upwards [hAev] with u hu
    have hL := like_nn u
    have hO : starOut u∈Icc (0:ℝ) 1 := (report u.1.2 u.2.2).property
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hL (pow_nonneg hO.1 _))]
    exact (mul_le_of_le_one_right hL (pow_le_one₀ hO.1 hO.2)).trans hu
  have hB (u : Input×Input) : highWarning_pairBudget (highArmPosterior u.1) (highArmPosterior u.2) (highArmPrior u.1) (highArmPrior u.2) =
      like u*(starOut u)^1-like u*(starOut u)^2 := by
    have he := highWarning_weightedVariance (a:=highArmPrior u.1) (b:=highArmPrior u.2)
      u.1.2.property u.2.2.property
    rw [pow_one,← mul_sub]
    exact he.symm
  have hPr : (∫ u:Input×Input,like u*(starOut u)^1 ∂ν.prod ν)=m := by
    let g : Input→ℝ := fun u=> (W u.1.val u.2.val)⁻¹
    have hG : Measurable g := by unfold g W; fun_prop
    have hh := projection hC hC fires_cont fires_affine hG
    have hL (u : Input×Input) : like u*(starOut u)^1=applyVal fires (after u)*g (before u) := by
      simp only [pow_one]
      change (W u.1.2.val u.2.2.val/W u.1.1.val u.2.1.val)*update u.1.2.val u.2.2.val=
        force u.1.2.val u.2.2.val*(W u.1.1.val u.2.1.val)⁻¹
      rw [div_mul_eq_mul_div,cancel u.1.2.property u.2.2.property.1,div_eq_mul_inv]
    simp only [hL]
    exact hh.trans hm1

  have hb : Integrable (fun u:Input×Input => highWarning_pairBudget (highArmPosterior u.1)
      (highArmPosterior u.2) (highArmPrior u.1) (highArmPrior u.2)) (ν.prod ν) :=
    (hP 1).sub (hP 2) |>.congr (Filter.Eventually.of_forall fun u=> (hB u).symm)
  have he : (∫ u:Input×Input, highWarning_pairBudget (highArmPosterior u.1)
      (highArmPosterior u.2) (highArmPrior u.1) (highArmPrior u.2) ∂ν.prod ν) = m-M := by
    simp only [hB]
    rw [integral_sub (hP 1) (hP 2),hPr]
    exact congrArg (m-·) hM
  have hm : Measurable highArmPrior := measurable_subtypeVal.comp measurable_fst
  have hs := highWarning_reference_tsum highArmPosterior highArmPrior hm ha hcal
  rw [highWarning_referenceValue highArmPrior hm ha hm0] at hs
  obtain ⟨hNN,hMon,_⟩ := highWarningRow_order highArmPosterior highArmPrior hA
    (ha.mono fun _ huv=>⟨huv.1.le,huv.2⟩) hI
  dsimp only
  simp only [raw_eq]
  exact ⟨hs,hNN,fun j t => (antitone_nat_of_succ_le
    (f:=fun i=>highWarningRow ν highArmPosterior highArmPrior i t) (fun i=> hMon i t)) (Nat.zero_le j),
    fun N => (integrated_budget highArmPosterior highArmPrior hA ha hI hb J N).trans_eq he⟩

theorem first_col {d : ℝ} (hd : 0 ≤ d) (P : ChannelLaw) (j : ℕ) :
    raw d P j 0 = taggedP d P j * normal d P := by
  simp only [raw,pow_zero,mul_one,tag_mass hd P]

theorem base_col {d : ℝ} (hd : 0 ≤ d) (P : ChannelLaw) :
    raw d P 0 0 = normal d P := by
  simpa only [raw,normal,highWMoment,pow_zero,mul_one] using highWeighted_poissonMoment hd P 0

theorem stationary_estimate {ρ : Law} {Γ : ChannelLaw}
    (hr : Regular ρ) (hΓ : Calibrated ρ Γ) {d : ℝ} (hd : 0≤d)
    (hfix : scalar d ρ=ρ)
    {M : ℝ} (hM : (∫ u, like u*((report u.1.2 u.2.2).val)^2 ∂stars d Γ)=M)
    (J : ℕ) (q : ℕ → ℝ) (hq : ∀ j, 0 ≤ q j)
    {h : ℝ} (hh : 0 < h)
    (hcap : 1-2*(∫ u : UnitInterval,u.val ∂ρ.toMeasure)-normal d (pushPair avoid_cont Γ Γ)^2 ≤ h)
    (hQ : ∀ j, q j ≤ ∑' t,resid d (pushPair avoid_cont Γ Γ) j t *
        raw d (pushPair avoid_cont Γ Γ) 0 t) :
    let m := ∫ u : UnitInterval,u.val ∂ρ.toMeasure
    estimate (1-2*m) h (taggedP d (pushPair avoid_cont Γ Γ)) q J ≤ m-M := by
  let P := pushPair avoid_cont Γ Γ
  have hp := highFull_mass_pos hr hΓ
  obtain ⟨hH,hx,hx0,hB⟩ := arm_identity hr hΓ hd hfix hM J
  refine estimate_le (raw d P) (taggedP d P) q J hh ?_ (tag_nonneg hd P) hq hx hx0 ?_
    (resid_nonneg hd P hp) (resid_step hd P hp) hH hQ hB
  · rwa [base_col hd]
  · intro j
    rw [first_col hd P j,base_col hd P]

#print axioms stationary_estimate
end Response.SATSign.Tagged
