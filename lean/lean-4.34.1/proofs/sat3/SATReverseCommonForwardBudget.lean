import SATReverseFixedReportPair
import SATReverseForwardWeight
import SATReverseForwardReader
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-! The actual one-sided expectation in XXV(7) only needs the
stationary inverse moment and a vanishing deterministic shape fit.
This version applies to the independent two-arm clause field
as well as a single variable field. -/
noncomputable section
open scoped Classical Topology ENNReal
open Set MeasureTheory Filter
namespace Response.SATModel.ReverseReport

section Fixed
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace J]
variable [Countable J] [MeasurableSingletonClass J]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

def fixedInvMean (f : Ω→ℝ) (r : Ω→J) : Ω→ℝ :=
  μ[f | (inferInstance : MeasurableSpace J).comap r]

def fixedPriceWeight (f : Ω→ℝ) (r : Ω→J) (p : Ω×Ω) : ℝ :=
  fixedInvMean (mΩ:=mΩ) μ f r p.1 * (max (f p.1) (f p.2))^8

omit [Countable J] [MeasurableSingletonClass J] [IsProbabilityMeasure μ] in
theorem fixedInvMean_nonneg {f : Ω→ℝ} (hf0 : ∀ x, 0≤f x) (r : Ω→J) :
    0≤ᵐ[μ] fixedInvMean (mΩ:=mΩ) μ f r := condExp_nonneg (.of_forall hf0)

omit [Countable J] [MeasurableSingletonClass J] in
theorem fixedInvMean_eighteen {f : Ω→ℝ} (hf : Integrable f μ) (h18 : Integrable (fun x => (f x)^18) μ)
    (h0 : ∀ x,0≤f x) {r : Ω→J} (hr : Measurable r) :
    Integrable (fun x => (fixedInvMean (mΩ:=mΩ) μ f r x)^18) μ ∧
      (∫ x,(fixedInvMean (mΩ:=mΩ) μ f r x)^18 ∂μ) ≤ ∫ x,(f x)^18 ∂μ := by
  let m := (inferInstance : MeasurableSpace J).comap r
  have hm := hr.comap_le
  have h := ConvexOn.map_condExp_le (μ:=μ) (m:=m) hm
    (convexOn_pow (𝕜:=ℝ) 18) ((continuous_pow 18).lowerSemicontinuous.lowerSemicontinuousOn _)
    (.of_forall h0) isClosed_Ici hf h18
  have hi : Integrable (fun x => (fixedInvMean (mΩ:=mΩ) μ f r x)^18) μ := by
    refine (integrable_condExp (μ:=μ) (m:=m) (f:=fun x => (f x)^18)).mono'
      (((stronglyMeasurable_condExp.mono hm).pow 18).aestronglyMeasurable) ?_
    filter_upwards [h] with x hx
    change ‖(μ[f|m] x)^18‖≤_
    rw [Real.norm_of_nonneg (Even.pow_nonneg (by decide : Even 18) _)]
    exact hx
  exact ⟨hi,(integral_mono_ae hi integrable_condExp h).trans_eq (integral_condExp hm)⟩

theorem fixedPriceWeight_eighteen {f : Ω→ℝ}
    (hfM : Measurable f) (hf : Integrable f μ) (h18 : Integrable (fun x => (f x)^18) μ)
    (h0 : ∀ x,0≤f x) {r : Ω→J} (hr : Measurable r) :
    Integrable (fun p => (fixedPriceWeight μ f r p)^2) (fixedReportPair μ r) ∧
      (∫ p,(fixedPriceWeight μ f r p)^2 ∂fixedReportPair μ r) ≤ 3*(∫ x,(f x)^18 ∂μ) := by
  let a := fixedInvMean (mΩ:=mΩ) μ f r
  let ν := fixedReportPair μ r
  let g : Ω×Ω→ℝ := fun p => (a p.1)^18+(f p.1)^18+(f p.2)^18
  have eF := fixedReportPair_fst μ r hr
  have eS := fixedReportPair_snd μ r hr
  have ha : Measurable a := (stronglyMeasurable_condExp.mono hr.comap_le).measurable
  have haI := fixedInvMean_eighteen μ hf h18 h0 hr
  have h1 : Integrable (fun p : Ω×Ω => (a p.1)^18) ν :=
    (integrable_map_measure (ha.pow_const _).aestronglyMeasurable measurable_fst.aemeasurable).1
      (eF.symm ▸ haI.1)
  have h2 : Integrable (fun p : Ω×Ω => (f p.1)^18) ν :=
    (integrable_map_measure (hfM.pow_const _).aestronglyMeasurable measurable_fst.aemeasurable).1
      (eF.symm ▸ h18)
  have h3 : Integrable (fun p : Ω×Ω => (f p.2)^18) ν :=
    (integrable_map_measure (hfM.pow_const _).aestronglyMeasurable measurable_snd.aemeasurable).1
      (eS.symm ▸ h18)
  have hA : ∀ᵐ p ∂ν,0≤a p.1 := by
    have h : ∀ᵐ x ∂μ,0≤a x := fixedInvMean_nonneg μ h0 r
    have hp : MeasurePreserving (Prod.fst : Ω×Ω→Ω) ν μ := ⟨measurable_fst,eF⟩
    exact hp.quasiMeasurePreserving.ae h
  have hE : (fun p => (fixedPriceWeight μ f r p)^2) ≤ᵐ[ν] g :=
    hA.mono fun p hp => power_weight_bound hp (h0 _) (h0 _)
  have hI : Integrable (fun p => (fixedPriceWeight μ f r p)^2) ν :=
    ((h1.add h2).add h3).mono'
      (((ha.comp measurable_fst).mul (((hfM.comp measurable_fst).max
        (hfM.comp measurable_snd)).pow_const 8)).pow_const 2).aestronglyMeasurable
      (hE.mono fun p hp => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hp)
  refine ⟨hI,?_⟩
  have hG := integral_mono_ae hI ((h1.add h2).add h3) hE
  have h12 : Integrable (fun p : Ω×Ω => (a p.1)^18+(f p.1)^18) ν := h1.add h2
  change _ ≤ ∫ p,(a p.1)^18+(f p.1)^18+(f p.2)^18 ∂ν at hG
  rw [integral_add h12 h3,integral_add h1 h2] at hG
  have haE : (∫ p : Ω×Ω,(a p.1)^18 ∂ν)=∫ x,(a x)^18 ∂μ := by
    rw [← show Measure.map Prod.fst ν=μ from eF]
    exact (integral_map measurable_fst.aemeasurable (ha.pow_const 18).aestronglyMeasurable).symm
  have hLE : (∫ p : Ω×Ω,(f p.1)^18 ∂ν)=∫ x,(f x)^18 ∂μ := by
    rw [← show Measure.map Prod.fst ν=μ from eF]
    exact (integral_map measurable_fst.aemeasurable (hfM.pow_const 18).aestronglyMeasurable).symm
  have hRE : (∫ p : Ω×Ω,(f p.2)^18 ∂ν)=∫ x,(f x)^18 ∂μ := by
    rw [← show Measure.map Prod.snd ν=μ from eS]
    exact (integral_map measurable_snd.aemeasurable (hfM.pow_const 18).aestronglyMeasurable).symm
  rw [haE,hLE,hRE] at hG
  exact hG.trans (by have h := haI.2; dsimp [a] at *; linarith only [h])

end Fixed

#print axioms fixedInvMean_eighteen
#print axioms fixedPriceWeight_eighteen
end Response.SATModel.ReverseReport

