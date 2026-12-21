module

public import Response.SATSign.FaceHighLaw
public import Response.SATSign.InverseBudget
public import Response.SAT.Node
public import Response.SAT.Prior
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset
open Response.SAT Response.ER Response.Observation

def highArmPosterior (u : Input) : ℝ := u.2.val
def highArmPrior (u : Input) : ℝ := u.1.val

private noncomputable def starOut (u : Input×Input) : ℝ := (report u.1.2 u.2.2).val

/-- Literal specialization to the previously defined Poisson arm and
weighted star. The second moment is the one observed after that same
star, so a fixed channel supplies the necessary equality, rather than
any new numeric prior law. -/
theorem highWarning_actual_arms {ρ : Law} {Γ : ChannelLaw}
    (hr : Regular ρ) (hΓ : Calibrated ρ Γ) {d : ℝ} (hd : 0≤d)
    (hfix : scalar d ρ=ρ)
    {M : ℝ} (hM : (∫ u, like u*((report u.1.2 u.2.2).val)^2 ∂stars d Γ)=M)
    (p q : ℕ→ℝ) (hp : ∀ j,0≤p j) (hq : ∀ j,0≤q j) (J : ℕ)
    (hm : 0<1-2*(∫ x : UnitInterval,x.val ∂ρ.toMeasure))
    (hcommon : ∀ j t,p j*highWarningRow (armPair d Γ).toMeasure highArmPosterior highArmPrior 0 t≤
        highWarningRow (armPair d Γ).toMeasure highArmPosterior highArmPrior j t)
    (hexcess : ∀ j,q j≤∑' t,
      (highWarningRow (armPair d Γ).toMeasure highArmPosterior highArmPrior j t-p j*highWarningRow (armPair d Γ).toMeasure highArmPosterior highArmPrior 0 t)*
        highWarningRow (armPair d Γ).toMeasure highArmPosterior highArmPrior 0 t) :
    let m := ∫ x : UnitInterval,x.val ∂ρ.toMeasure
    let H := 1-2*m
    H*p 1+q 1+(p 1*(H*p 2+q 2)+p 2*q 1)/2+
        (∑ j∈range J,(H*p (j+2)+q (j+2))^2/H) ≤m-M := by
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
  apply highWarning_cut_of_arms highArmPosterior highArmPrior (measurable_subtypeVal.comp measurable_fst)
    hA ha hI hcal hm hm0
  · exact (hP 1).sub (hP 2) |>.congr (Filter.Eventually.of_forall fun u=> (hB u).symm)
  · simp only [hB]
    rw [integral_sub (hP 1) (hP 2),hPr]
    exact congrArg (m-·) hM
  · exact hp
  · exact hq
  · exact hcommon
  · exact hexcess

end Response.SATSign
