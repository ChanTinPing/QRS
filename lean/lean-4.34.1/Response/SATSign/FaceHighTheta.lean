module

public import Response.SATSign.FaceHighStationary
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset Filter
open Response.ER (UnitInterval Law)
open Response.SAT

/-- Calibrated Jensen in a form that accepts unbounded measurable prices.
The check is the one-square tangent bound for the product of a survival
and a nonempty power of its complement. -/
theorem highBlue_cond_bound {Q : Law} {P : ChannelLaw}
    (hCal : Calibrated Q P) {g : UnitInterval→ℝ} (hg : Measurable g)
    (hI : Integrable g Q.toMeasure) (hpos : 0≤ᵐ[Q.toMeasure] g)
    {j : ℕ} (hj : 0<j) :
    (∫ u:Input,u.2.val*(1-u.2.val)^j*g u.1 ∂P.toMeasure)≤
      ∫ a:UnitInterval,a.val*(1-a.val)*g a ∂Q.toMeasure := by
  let l (u : Input) := u.2.val*(1-u.2.val)^j
  let a (x : UnitInterval) := 1-2*x.val
  let b (x : UnitInterval) := x.val^2
  have hMap := hCal.fst
  have hG : Integrable (fun u:Input=>g u.1) P.toMeasure := by
    rw [← hMap] at hI
    exact hI.comp_measurable measurable_fst
  have hA : Measurable a := by unfold a; fun_prop
  have hB : Measurable b := by unfold b; fun_prop
  have aBound (x : UnitInterval) : ‖a x‖≤1 := by
    rw [Real.norm_eq_abs,abs_le]
    unfold a
    constructor <;> linarith only [x.property.1,x.property.2]
  have bBound (x : UnitInterval) : ‖b x‖≤1 := by
    unfold b
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ x.property.1 x.property.2
  have lBound (u : Input) : ‖l u‖≤1 := by
    unfold l
    have hp : 0≤(1-u.2.val)^j := pow_nonneg (sub_nonneg.2 u.2.property.2) _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg u.2.property.1 hp)]
    exact (mul_le_of_le_one_right u.2.property.1
      (pow_le_one₀ (sub_nonneg.2 u.2.property.2) (sub_le_self _ u.2.property.1))).trans u.2.property.2
  have hLI : Integrable (fun u:Input=>l u*g u.1) P.toMeasure :=
    hG.bdd_mul (by unfold l; fun_prop) (Eventually.of_forall lBound)
  have hAG : Integrable (fun x=>a x*g x) Q.toMeasure :=
    hI.bdd_mul hA.aestronglyMeasurable (Eventually.of_forall aBound)
  have hBG : Integrable (fun x=>b x*g x) Q.toMeasure :=
    hI.bdd_mul hB.aestronglyMeasurable (Eventually.of_forall bBound)
  have hAA : Measurable (fun x=>a x*g x) := hA.mul hg
  have hBB : Measurable (fun x=>b x*g x) := hB.mul hg
  have hMA : Integrable (fun u:Input=>a u.1*g u.1) P.toMeasure := by
    rw [← hMap] at hAG
    exact hAG.comp_measurable measurable_fst
  have hMB : Integrable (fun u:Input=>b u.1*g u.1) P.toMeasure := by
    rw [← hMap] at hBG
    exact hBG.comp_measurable measurable_fst
  have hMC : Integrable (fun u:Input=>u.2.val*(a u.1*g u.1)) P.toMeasure :=
    hMA.bdd_mul (measurable_subtypeVal.comp measurable_snd).aestronglyMeasurable
      (c:=1) (Eventually.of_forall fun u=>by rw [Real.norm_eq_abs,abs_of_nonneg u.2.property.1]; exact u.2.property.2)
  have hgPos : ∀ᵐ u:Input ∂P.toMeasure,0≤g u.1 := by
    rw [← hMap] at hpos
    exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_le measurable_const hg)).1 hpos
  have H := integral_mono_ae hLI (hMC.add hMB) (by
    filter_upwards [hgPos] with u hu
    have hp := pow_le_pow_of_le_one (sub_nonneg.2 u.2.property.2) (sub_le_self _ u.2.property.1)
      (show (1:ℕ)≤j from hj)
    rw [pow_one] at hp
    have hh := mul_le_mul_of_nonneg_left hp u.2.property.1
    have ht : l u≤u.2.val*a u.1+b u.1 := by
      unfold l a b
      nlinarith only [hh,sq_nonneg (u.2.val-u.1.val)]
    have h := mul_le_mul_of_nonneg_right ht hu
    change l u*g u.1≤u.2.val*(a u.1*g u.1)+b u.1*g u.1
    nlinarith only [h] )
  change _≤∫ u:Input,u.2.val*(a u.1*g u.1)+b u.1*g u.1 ∂P.toMeasure at H
  rw [integral_add hMC hMB, highCalibrated_weighted_projection hCal hAA] at H
  have hEq : (∫ u:Input,b u.1*g u.1 ∂P.toMeasure)=∫ x:UnitInterval,b x*g x ∂Q.toMeasure := by
    rw [← hMap,integral_map_of_stronglyMeasurable measurable_fst hBB.stronglyMeasurable]
  rw [hEq,← integral_add (hAG.bdd_mul measurable_subtypeVal.aestronglyMeasurable
    (c:=1) (Eventually.of_forall fun u=>by rw [Real.norm_eq_abs,abs_of_nonneg u.property.1]; exact u.property.2)) hBG] at H
  refine H.trans_eq (integral_congr_ae (Eventually.of_forall fun u=>?_))
  change u.val*(a u*g u)+b u*g u=u.val*(1-u.val)*g u
  unfold a b
  ring

theorem highBlueTheta_bound {prior : Law} {Γ : ChannelLaw} (hr : Regular prior)
    (hCal : Calibrated prior Γ) {d : ℝ} (hd : 0≤d) {j : ℕ} (hj : 0<j) :
    highBlueTheta d Γ j≤d*(lawMoment prior 2)^2 := by
  let P := pushPair avoid_cont Γ Γ
  let Q := pushScalar avoid_cont prior prior
  let g (x : UnitInterval) := invValue x-1
  have hg : Measurable g := invValue_meas.sub measurable_const
  have hc : Calibrated Q P := hCal.push hCal avoid_cont avoid_affine
  have hI : Integrable g Q.toMeasure := (pairInv_push hr).1.sub (integrable_const _)
  have hp : ∀ᵐ a ∂Q.toMeasure,0<a.val := positive_avoid hr
  have hn : 0≤ᵐ[Q.toMeasure] g := by
    filter_upwards [hp] with a ha
    exact sub_nonneg.2 ((one_le_inv₀ ha).2 a.property.2)
  have H := highBlue_cond_bound hc hg hI hn hj
  unfold highBlueTheta
  refine mul_le_mul_of_nonneg_left (H.trans_eq ?_) hd
  have hEq := integral_congr_ae (μ:=Q.toMeasure) (f:=fun a:UnitInterval=>a.val*(1-a.val)*g a)
    (g:=fun a:UnitInterval=>(1-a.val)^2) (by
      filter_upwards [hp] with a ha
      unfold g invValue
      field_simp [ha.ne'])
  rw [hEq]
  change (∫ a:UnitInterval,(1-a.val)^2 ∂(independent prior prior).map (Function.uncurry avoid))=_
  rw [integral_map avoid_cont.measurable.aemeasurable (by fun_prop : Measurable (fun a:UnitInterval=>(1-a.val)^2)).aestronglyMeasurable]
  have he (u : Input) : (1-(Function.uncurry avoid u).val)^2=u.1.val^2*u.2.val^2 := by
    change (1-(1-u.1.val*u.2.val))^2=_
    rw [sub_sub_cancel,mul_pow]
  simp only [he,independent,lawMoment,pow_two]
  exact integral_prod_mul (fun x:UnitInterval=>x.val*x.val) (fun x:UnitInterval=>x.val*x.val)

end Response.SATSign
