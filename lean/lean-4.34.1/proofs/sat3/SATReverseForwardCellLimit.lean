module

public import SATReverseForwardChargeCountable
public import SATReverseCommonForwardLimit
@[expose] public section

/-! ENNReal form of (7) as an actual sum, fitted to the local
weighted KL and the countable exact path reversal. -/
noncomputable section
open scoped Classical ENNReal Topology
open Set MeasureTheory Filter
namespace Response.SATModel.ReverseReport

theorem forwardCharge_lintegral_eq {A J : Type*} [mA : MeasurableSpace A] [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] (μ : Measure A) [IsProbabilityMeasure μ]
    {b f : A→ℝ} (hbM : Measurable b) (hb : Integrable b μ)
    (hb18 : Integrable (fun a=>(b a)^18) μ) (hb0 : ∀ a,0≤b a)
    (hf : Measurable f) (hf01 : ∀ a,f a∈Icc 0 1) {r : A→J} (hr : Measurable r) :
    (∫⁻ p,ENNReal.ofReal (fixedInvMean μ b r p.1*cavityPairCharge b f p) ∂fixedReportPair μ r) =
      ENNReal.ofReal (∫ p,fixedPriceWeight μ b r p * (fixedScalarGap f p)^2 ∂fixedReportPair μ r) := by
  let ξ := fixedReportPair μ r
  let _ : IsProbabilityMeasure ξ := fixedReportPair_probability μ r hr
  let W := fixedPriceWeight μ b r
  let D := fixedScalarGap f
  have hW : Measurable W := ((stronglyMeasurable_condExp.mono hr.comap_le).measurable.comp
    measurable_fst).mul (((hbM.comp measurable_fst).max (hbM.comp measurable_snd)).pow_const 8)
  have hD : Measurable D := continuous_abs.measurable.comp
    ((hf.comp measurable_fst).sub (hf.comp measurable_snd))
  have hA : ∀ᵐ p ∂ξ,0≤W p := by
    have hF : MeasurePreserving Prod.fst ξ μ := ⟨measurable_fst,fixedReportPair_fst μ r hr⟩
    exact (hF.quasiMeasurePreserving.ae (fixedInvMean_nonneg μ hb0 r)).mono fun p hp=>
      mul_nonneg hp (Even.pow_nonneg (by decide : Even 8) _)
  have hI : Integrable (fun p=>W p*(D p)^2) ξ := by
    let t := fun p=>1+(W p)^2
    have ht : Integrable t ξ := (integrable_const 1).add
      (fixedPriceWeight_eighteen μ hbM hb hb18 hb0 hr).1
    refine ht.mono' (hW.mul (hD.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [hA] with p hp
    rw [Real.norm_of_nonneg (mul_nonneg hp (sq_nonneg _))]
    have h1 := (fixedScalarGap_range hf01 p).2
    have h0 := (fixedScalarGap_range hf01 p).1
    apply (mul_le_of_le_one_right hp (pow_le_one₀ h0 h1)).trans
    dsimp only [t]
    nlinarith only [sq_nonneg (W p - 1/2)]
  have he : (fun p=>fixedInvMean μ b r p.1*cavityPairCharge b f p)=
      fun p=>W p*(D p)^2 := by
    funext p
    simp only [cavityPairCharge,fixedPriceWeight,fixedScalarGap,W,D,mul_assoc]
  rw [lintegral_congr (fun p=>congrArg ENNReal.ofReal (congrFun he p))]
  exact (ofReal_integral_eq_lintegral_ofReal hI (hA.mono fun p hp=>mul_nonneg hp (sq_nonneg _))).symm

theorem fixedForwardCells_vanish {A : Type*} [mA : MeasurableSpace A] {J : ℕ→Type}
    [∀ n,MeasurableSpace (J n)] [∀ n,Countable (J n)] [∀ n,MeasurableSingletonClass (J n)]
    (μ : Measure A) [IsProbabilityMeasure μ]
    {b f : A→ℝ} (hbM : Measurable b) (hb : Integrable b μ)
    (hb18 : Integrable (fun a=>(b a)^18) μ) (hb0 : ∀ a,0≤b a)
    (hf : Measurable f) (hf01 : ∀ a,f a∈Icc 0 1) (r : ∀ n,A→J n)
    (hr : ∀ n,Measurable (r n)) (approx : ∀ n,J n→ℝ)
    (hA : ∀ n j,approx n j∈Icc 0 1)
    (hL : Tendsto (fun n=>∫ a,|f a-approx n (r n a)| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∑' j,μ (r n ⁻¹' {j}) * ENNReal.ofReal (∫ a,b a ∂reportCavity μ (r n) j) *
      (∫⁻ p,ENNReal.ofReal (cavityPairCharge b f p)
        ∂(reportCavity μ (r n) j).prod (reportCavity μ (r n) j))) atTop (𝓝 0) := by
  have h := fixedPriceVanishes μ hf hf01 hbM hb hb18 hb0 r hr approx hA hL
  have he (n : ℕ) := (forward_charge_countable μ b f hb hb0 (hr n)).symm.trans
    (forwardCharge_lintegral_eq μ hbM hb hb18 hb0 hf hf01 (hr n))
  have hC := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  simpa only [ENNReal.ofReal_zero] using hC.congr (fun n=>(he n).symm)

#print axioms forwardCharge_lintegral_eq
#print axioms fixedForwardCells_vanish
end Response.SATModel.ReverseReport

