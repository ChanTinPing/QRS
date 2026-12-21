module

public import SATReverseActualBitRefresh
public import SATReverseActualSocketKLLimit
@[expose] public section

/-! Disintegrate the true marked experiment, not a separately
postulated bit channel. Conditioning jointly on a visible set and
a bit is the normalized bit tilt of the visible set's bare law.
The proof identifies both the original mass and the tilted law. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory Filter ProbabilityTheory
namespace Response.SATModel.ReverseReport

variable {B M W : Type*} [MeasurableSpace B] [MeasurableSpace M] [MeasurableSpace W]

theorem bareMarked_push {μ : Measure B} [IsProbabilityMeasure μ] {ν : Measure W}
    {f : B→W} (hf : MeasurePreserving f μ ν)
    {κ : Kernel B M} [IsMarkovKernel κ]
    {Z : Set M} (hZ : MeasurableSet Z)
    {g : W→ℝ} (hg : Measurable g)
    (hK : ∀ᵐ p ∂μ,κ p Z=ENNReal.ofReal (g (f p)))
    {S : Set W} (hS : MeasurableSet S) :
    ((μ ⊗ₘ κ).restrict ((f ⁻¹' S) ×ˢ Z)).map (f ∘ Prod.fst) =
      (ν.restrict S).withDensity (fun w=>ENNReal.ofReal (g w)) := by
  ext T hT
  rw [Measure.map_apply (hf.measurable.comp measurable_fst) hT,
    Measure.restrict_apply (hT.preimage (hf.measurable.comp measurable_fst))]
  have he : (f ∘ Prod.fst) ⁻¹' T ∩ ((f ⁻¹' S) ×ˢ Z)=(f ⁻¹' (T ∩ S)) ×ˢ Z := by
    ext p
    exact and_assoc.symm
  rw [he,Measure.compProd_apply_prod ((hT.inter hS).preimage hf.measurable) hZ,
    withDensity_apply _ hT,Measure.restrict_restrict hT,← hf.map_eq,
    Measure.restrict_map hf.measurable (hT.inter hS),
    lintegral_map (show Measurable (fun w=>ENNReal.ofReal (g w)) from ENNReal.measurable_ofReal.comp hg) hf.measurable]
  exact lintegral_congr_ae (ae_restrict_of_ae hK)

theorem bareMarked_selected {μ : Measure B} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {f : B→W} (hf : MeasurePreserving f μ ν)
    {κ : Kernel B M} [IsMarkovKernel κ]
    {Z : Set M} (hZ : MeasurableSet Z)
    {y : W→ℝ} (hy : Measurable y) (hY : ∀ w,y w∈Icc 0 1) (b : Bool)
    (hK : ∀ᵐ p ∂μ,κ p Z=ENNReal.ofReal (bitMass (y (f p)) b))
    {S : Set W} (hS : MeasurableSet S)
    (hLive : (μ ⊗ₘ κ) ((f ⁻¹' S) ×ˢ Z)≠0) :
    let ρ := ProbabilityTheory.cond ν S
    (μ ⊗ₘ κ) ((f ⁻¹' S) ×ˢ Z) = ν S * ENNReal.ofReal (reverseBitMean ρ y b) ∧
    (ProbabilityTheory.cond (μ ⊗ₘ κ) ((f ⁻¹' S) ×ˢ Z)).map (f ∘ Prod.fst) =
      positiveTilt (μ:=ρ) (fun w=>bitMass (y w) b/reverseBitMean ρ y b) := by
  let E := (f ⁻¹' S) ×ˢ Z
  let ρ := ProbabilityTheory.cond ν S
  let g := fun w=>bitMass (y w) b
  let R := (μ ⊗ₘ κ).restrict E
  let F := f ∘ (Prod.fst : B×M→B)
  have hF : Measurable F := hf.measurable.comp measurable_fst
  have hm : Measurable g := reverseBit_measurable hy b
  have hmap : R.map F=(ν.restrict S).withDensity (fun w=>ENNReal.ofReal (g w)) :=
    bareMarked_push hf hZ hm hK hS
  have hmass : R.map F univ=(μ ⊗ₘ κ) E := by
    rw [Measure.map_apply hF MeasurableSet.univ,Set.preimage_univ]
    exact Measure.restrict_apply_univ _
  have hS0 : ν S≠0 := by
    intro e
    rw [hmap,Measure.restrict_eq_zero.mpr e] at hmass
    exact hLive (by simpa using hmass.symm)
  rw [← cond_event_restore ν hS0,withDensity_smul_measure] at hmap
  let _ : IsProbabilityMeasure ρ := cond_isProbabilityMeasure hS0
  have h0 (w : W) : 0≤g w := (bitMass_mem (hY w) b).1
  have hi : Integrable g ρ := (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (.of_forall fun w=>by rw [Real.norm_of_nonneg (h0 w)]; exact (bitMass_mem (hY w) b).2)
  have hm' : (μ ⊗ₘ κ) E=ν S*ENNReal.ofReal (reverseBitMean ρ y b) := by
    rw [← hmass,hmap,_root_.smul_apply,smul_eq_mul]
    exact congrArg (fun v=>ν S*v) (positiveTilt_mass hi h0)
  have hp : 0<reverseBitMean ρ y b := by
    by_contra h
    apply hLive
    rw [hm',ENNReal.ofReal_of_nonpos (le_of_not_gt h),mul_zero]
  refine ⟨hm',?_⟩
  change (ProbabilityTheory.cond (μ ⊗ₘ κ) E).map F=_
  rw [ProbabilityTheory.cond,Measure.map_smul _ hF.aemeasurable,←hmass]
  change normLaw (R.map F)=_
  rw [hmap,normLaw_smul _ hS0 (measure_ne_top _ _)]
  exact normLaw_realLikelihood_eq_paid ρ hm hi (.of_forall h0) hp

theorem selected_cavity_likelihood {μ : Measure B} {ν : Measure W} {f : B→W}
    (hf : Measurable f) {y : W→ℝ} (hy : Measurable y) {g : B→ℝ}
    (hg : ∀ᵐ p ∂μ,y (f p)=g p) (b : Bool)
    (hmap : μ.map f=positiveTilt (μ:=ν) (fun w=>bitMass (y w) b/reverseBitMean ν y b)) :
    meanCompatCavity μ g=reverseBitLikelihood ν y b := by
  funext x
  unfold reverseBitLikelihood meanCompatCavity meanCompatInt
  rw [← hmap,integral_map hf.aemeasurable
    (show Measurable (fun w=>compat x.val (y w)) from
      (measurable_const.sub (measurable_const.mul hy)).inv).aestronglyMeasurable]
  exact integral_congr_ae (hg.mono fun _ hp=>congrArg (compat x.val) hp.symm)

#print axioms selected_cavity_likelihood
#print axioms bareMarked_push
#print axioms bareMarked_selected
end Response.SATModel.ReverseReport
