module

public import SATReverseAnglePrice
public import SATReverseHellingerLimit
public import SATReverseHellingerExtremes
@[expose] public section

/-! Transform a bound on the average paid derivative into a
Hellinger bound on the same path law. This is independent of how the
physical path count and derivative comparison were originally proved. -/
noncomputable section
open scoped Topology
open Set MeasureTheory Filter Real
namespace Response.SATModel.ReverseReport

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]

theorem pathHellinger_angle {F R : Ω → ℝ → ℝ} {a b η B : ℝ}
    (hab : a<b) (ha : 0<a) (hb : b<π/2) (hη : 0<η) (hB : 0≤B)
    (hF : Measurable (fun p : Ω × ℝ => F p.1 p.2))
    (hR : Measurable (fun p : Ω × ℝ => R p.1 p.2))
    (hPath : ∀ᵐ z ∂μ,
      F z (angleField a)=F z (angleField b) ∨
      ((∀ t∈Icc a b,HasDerivAt (F z) (R z (angleField t)) (angleField t)) ∧
       (∀ t∈Icc a b,F z (angleField t)∈Ioo 0 1) ∧
       ContinuousOn (fun t => R z (angleField t)) (Icc a b)))
    (hM : ∀ x∈Ioo (0:ℝ) 1,
      let P := fun z => (R z x)^2 * max 0 (twoEndFee η (F z x))
      Integrable P μ ∧ (∫ z,P z ∂μ)≤B*twoEndFee η x) :
    Integrable (fun z => bernRootSq (F z (angleField a)) (F z (angleField b))) μ ∧
      (∫ z,bernRootSq (F z (angleField a)) (F z (angleField b)) ∂μ) ≤
        (b-a)^2*((max 1 η⁻¹)*(max 1 η)*B) := by
  let J := fun z => bernRootSq (F z (angleField a)) (F z (angleField b))
  let W := fun t => (angleVelocity t)^2/4*(max 1 η⁻¹)
  let P := fun z x => (R z x)^2 * max 0 (twoEndFee η (F z x))
  let K := fun z t => W t * P z (angleField t)
  have hJ : Measurable J := by
    have hFa : Measurable (fun z => F z (angleField a)) := hF.comp (measurable_id.prodMk measurable_const)
    have hFb : Measurable (fun z => F z (angleField b)) := hF.comp (measurable_id.prodMk measurable_const)
    have hs : Measurable Real.sqrt := Real.continuous_sqrt.measurable
    have hsa : Measurable (fun z => √(F z (angleField a))) := hs.comp hFa
    have hsb : Measurable (fun z => √(F z (angleField b))) := hs.comp hFb
    have hta : Measurable (fun z => √(1-F z (angleField a))) :=
      hs.comp (measurable_const.sub hFa)
    have htb : Measurable (fun z => √(1-F z (angleField b))) :=
      hs.comp (measurable_const.sub hFb)
    unfold J bernRootSq
    exact ((hsa.sub hsb).pow_const (2 : ℕ)).add ((hta.sub htb).pow_const (2 : ℕ))
  have hA : Measurable angleField := by unfold angleField; fun_prop
  have hK : Measurable (fun p : Ω × ℝ => K p.1 p.2) := by
    have hf : Measurable (fun p : Ω × ℝ => F p.1 (angleField p.2)) :=
      hF.comp (measurable_fst.prodMk (hA.comp measurable_snd))
    have hr : Measurable (fun p : Ω × ℝ => R p.1 (angleField p.2)) :=
      hR.comp (measurable_fst.prodMk (hA.comp measurable_snd))
    have hf' : Measurable (fun p : Ω × ℝ => twoEndFee η (F p.1 (angleField p.2))) := by
      unfold twoEndFee
      exact ((measurable_const.sub hf).inv).add (measurable_const.div hf)
    have hp : Measurable (fun p : Ω × ℝ => P p.1 (angleField p.2)) :=
      (hr.pow_const (2 : ℕ)).mul (measurable_const.max hf')
    have hw : Measurable W := by
      unfold W angleVelocity
      fun_prop
    have hw' : Measurable (fun p : Ω × ℝ => W p.2) := hw.comp measurable_snd
    exact hw'.mul hp
  have hW (t : ℝ) : 0≤W t :=
    mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (zero_le_one.trans (le_max_left _ _))
  have h0 (z : Ω) (t : ℝ) : 0≤K z t :=
    mul_nonneg (hW t) (mul_nonneg (sq_nonneg _) (le_max_left _ _))
  have hPath' : ∀ᵐ z ∂μ,J z≤(b-a)*∫ t in a..b,K z t := by
    filter_upwards [hPath] with z h
    rcases h with he|⟨hD,hY,hC⟩
    · change bernRootSq _ _ ≤ _
      rw [he]
      simp only [bernRootSq,sub_self,zero_pow (by norm_num : (2:ℕ)≠0),add_zero]
      exact mul_nonneg (sub_nonneg.mpr hab.le)
        (intervalIntegral.integral_nonneg_of_forall hab.le (h0 z))
    · have hI := angle_hellinger_interval hab hη hD hY hC
      refine hI.trans_eq ?_
      congr 1
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hab.le] at ht
      have hV := hY t ht
      have hfee : 0≤twoEndFee η (F z (angleField t)) :=
        add_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hV.2.le)) (div_nonneg hη.le hV.1.le)
      unfold K W P
      rw [max_eq_right hfee]
      ring
  have hT : ∀ᵐ t ∂volume.restrict (Ioc a b),t∈Ioo (0:ℝ) (π/2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ⟨ha.trans ht.1,ht.2.trans_lt hb⟩
  have hI : ∀ᵐ t ∂volume.restrict (Ioc a b), Integrable (fun z => K z t) μ := by
    filter_upwards [hT] with t ht
    exact (hM _ (angleField_mem_Ioo ht)).1.const_mul _
  have hBound : ∀ᵐ t ∂volume.restrict (Ioc a b),
      (∫ z,K z t ∂μ)≤(max 1 η⁻¹)*(max 1 η)*B := by
    filter_upwards [hT] with t ht
    change (∫ z,W t * P z (angleField t) ∂μ)≤_
    rw [integral_const_mul]
    exact angle_scalar_price hB ht (hM _ (angleField_mem_Ioo ht)).2
  exact pathCharge_integral hab hJ.aestronglyMeasurable hK h0
    (Eventually.of_forall fun z => add_nonneg (sq_nonneg _) (sq_nonneg _)) hPath' hI hBound

#print axioms pathHellinger_angle
end Response.SATModel.ReverseReport

