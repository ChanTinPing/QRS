module

public import SATEnergyCountableReadFiltration
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.MeasurableIntegral
@[expose] public section

/-! A true normalized conditional atom, with an arbitrary retained outer
state. The mark is computed on the same sampled record. This form avoids
installing a regular conditional distribution on the full latent space. -/
noncomputable section
open scoped Classical ENNReal MeasureTheory Topology
open MeasureTheory ProbabilityTheory Filter Set
namespace Response.SATModel.EnergyBridge

section
variable {P X C : Type} [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace C]
  [Countable C] [MeasurableSingletonClass C]

def parameterizedReadMean (K : Kernel P X) (B : P×X→C) (f : P×X→ℝ) (z : P×C) : ℝ :=
  finiteReadMean (K z.1) (fun x=>B (z.1,x)) (fun x=>f (z.1,x)) z.2

theorem parameterizedReadMean_measurable (K : Kernel P X) [IsMarkovKernel K]
    {B : P×X→C} (hB : Measurable B) {f : P×X→ℝ} (hf : Measurable f) :
    Measurable (parameterizedReadMean K B f) := by
  apply measurable_from_prod_countable_left
  intro c
  let S := B ⁻¹' ({c} : Set C)
  have hS : MeasurableSet S := hB (measurableSet_singleton c)
  have hI : Measurable (fun p=>∫ x,(S.indicator f) (p,x) ∂K p) :=
    ((hf.indicator hS).stronglyMeasurable.integral_kernel_prod_right' (κ:=K)).measurable
  have hM : Measurable (fun p=>∫⁻ x,(S.indicator (1 : P×X→ℝ≥0∞)) (p,x) ∂K p) :=
    (measurable_const.indicator hS).lintegral_kernel_prod_right' (κ:=K)
  have he (p : P) : parameterizedReadMean K B f (p,c) =
      (∫ x,(S.indicator f) (p,x) ∂K p) /
        (∫⁻ x,(S.indicator (1 : P×X→ℝ≥0∞)) (p,x) ∂K p).toReal := by
    let U := (fun x=>B (p,x)) ⁻¹' ({c} : Set C)
    have hU : MeasurableSet U := (hB.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton c)
    change (∫ x in U,f (p,x) ∂K p)/(K p).real U=
      (∫ x,U.indicator (fun x=>f (p,x)) x ∂K p) /
        (∫⁻ x,U.indicator 1 x ∂K p).toReal
    rw [integral_indicator hU,lintegral_indicator_one hU]
    rfl
  have hc := hI.div (ENNReal.measurable_toReal.comp hM)
  change Measurable (fun p => (∫ x,(S.indicator f) (p,x) ∂K p) /
    (∫⁻ x,(S.indicator (1 : P×X→ℝ≥0∞)) (p,x) ∂K p).toReal) at hc
  simpa only [he] using hc

omit [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C] in
theorem parameterizedReadMean_unit (K : Kernel P X) [IsMarkovKernel K]
    {B : P×X→C} {f : P×X→ℝ} (h₁ : ∀ w,‖f w‖≤1) (z : P×C) :
    ‖parameterizedReadMean K B f z‖≤1 := by
  let U := (fun x=>B (z.1,x)) ⁻¹' ({z.2} : Set C)
  change ‖(∫ x in U,f (z.1,x) ∂K z.1)/(K z.1).real U‖≤1
  by_cases hz : (K z.1).real U=0
  · simp [hz]
  · have hpos : 0<(K z.1).real U := lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg hpos.le]
    exact (div_le_iff₀ hpos).mpr (by
      simpa only [Real.norm_eq_abs] using
        norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top (K z.1) U)
          (.of_forall fun x=>h₁ (z.1,x)))

theorem actual_parameterizedReadMean_condExp (μ : Measure P) [IsFiniteMeasure μ]
    (K : Kernel P X) [IsMarkovKernel K] {B : P×X→C} (hB : Measurable B)
    {f : P×X→ℝ} (hf : Measurable f) (h₁ : ∀ w,‖f w‖≤1) :
    (fun w : P×X=>parameterizedReadMean K B f (w.1,B w))=ᵐ[μ⊗ₘ K]
      (μ⊗ₘ K)[f | (inferInstance : MeasurableSpace (P×C)).comap (fun w : P×X=>(w.1,B w))] := by
  let R : P×X→P×C := fun w=>(w.1,B w)
  let G := parameterizedReadMean K B f ∘ R
  have hR : Measurable R := measurable_fst.prodMk hB
  have hM := parameterizedReadMean_measurable K hB hf
  have hFint : Integrable f (μ⊗ₘ K) :=
    (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (.of_forall h₁)
  have hGint : Integrable G (μ⊗ₘ K) :=
    (integrable_const (1:ℝ)).mono' (hM.comp hR).aestronglyMeasurable
      (.of_forall fun w=>parameterizedReadMean_unit K h₁ (R w))
  change G=ᵐ[μ⊗ₘ K] (μ⊗ₘ K)[f | (inferInstance : MeasurableSpace (P×C)).comap R]
  refine ae_eq_condExp_of_forall_setIntegral_eq hR.comap_le hFint (fun _ _ _=>hGint.integrableOn) ?_ ?_
  · rintro _ ⟨T,hT,rfl⟩ _
    let S := R ⁻¹' T
    have hS : MeasurableSet S := hR hT
    change ∫ w in S,G w ∂(μ⊗ₘ K) = ∫ w in S,f w ∂(μ⊗ₘ K)
    rw [← integral_indicator hS,← integral_indicator hS,
      Measure.integral_compProd (hGint.indicator hS),Measure.integral_compProd (hFint.indicator hS)]
    apply integral_congr_ae (.of_forall ?_)
    intro p
    let read : X→C := fun x=>B (p,x)
    let U := (fun c : C=>(p,c)) ⁻¹' T
    let V := read ⁻¹' U
    let fp : X→ℝ := fun x=>f (p,x)
    have hm : Measurable (fun x : X=>(p,x)) := measurable_const.prodMk measurable_id
    have hr : Measurable read := hB.comp hm
    have hV : MeasurableSet V := hr (hT.preimage (measurable_const.prodMk measurable_id))
    have hV' : MeasurableSet[(inferInstance : MeasurableSpace C).comap read] V :=
      ⟨U,hT.preimage (measurable_const.prodMk measurable_id),rfl⟩
    have hFp : Integrable fp (K p) :=
      (integrable_const (1:ℝ)).mono' (hf.comp hm).aestronglyMeasurable (.of_forall fun x=>h₁ (p,x))
    have hRepl := countableReadMean_ae_condExp (K p) hr fp hFp (fun x=>h₁ (p,x))
    change (∫ x,V.indicator (fun x=>finiteReadMean (K p) read fp (read x)) x ∂K p)=
      ∫ x,V.indicator fp x ∂K p
    rw [integral_indicator hV,integral_indicator hV]
    exact (setIntegral_congr_ae hV (hRepl.mono (fun x hx _=>hx))).trans
      (setIntegral_condExp hr.comap_le hFp hV')
  · have hr : @Measurable (P×X) (P×C)
        ((inferInstance : MeasurableSpace (P×C)).comap R) inferInstance R :=
      Measurable.of_comap_le le_rfl
    exact (hM.comp hr).stronglyMeasurable.aestronglyMeasurable

end

#print axioms parameterizedReadMean_measurable
#print axioms actual_parameterizedReadMean_condExp
end Response.SATModel.EnergyBridge

