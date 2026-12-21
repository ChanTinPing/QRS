module

public import SATEnergyAllChildBitsProduct
public import SATEnergyActualSelectedStar
public import SATEnergyRerootPhysicalChild
@[expose] public section

/-!
This is the actual existing halfFullKernel, not a replacement transition.
Decode the physical labelled child reports from its genuine history.
After disclosing the complete child-warning vector the rest of those
reports has the independent cavity laws restricted to their own bits.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter
namespace Response.SATModel.EnergyBridge

def decodeActualChildren (p : WholeHalf) (r : MarkedPath) : ChildHistoryFamily p :=
  fun c => shiftedHalfHistory p r (physicalChildAddress p c)

theorem decodeActualChildren_measurable (p : WholeHalf) : Measurable (decodeActualChildren p) := by
  apply Measurable.of_eval
  intro c
  apply Measurable.of_eval
  intro d
  change Measurable (fun r : MarkedPath =>
    (wholeChild (physicalChildAddress p c) p,subAddressCode (physicalChildAddress p c) (r (d+1)).2))
  exact measurable_const.prodMk
    ((Measurable.of_discrete (f:=subAddressCode (physicalChildAddress p c))).comp
      (measurable_snd.comp (measurable_pi_apply (d+1))))

theorem decodeActualChildren_assembled (p : WholeHalf) (r : ChildHistoryFamily p)
    (hr : ∀ c d,(r c d).1=indexedPhysicalHalf p c) :
    decodeActualChildren p (assembledHalf p r)=r := by
  funext c d
  apply Prod.ext
  · exact (hr c d).symm
  · ext a
    exact (mem_subAddressCode _ _ _).trans (cons_mem_joinedCodes p _ _ c a)

theorem decodeActualChildren_assembled_ae :
    ∀ᵐ p ∂wholeBareLaw,decodeActualChildren p ∘ assembledHalf p =ᵐ[rawChildHistories p] id := by
  let Good := fun p : WholeHalf =>
    ∀ᵐ r ∂halfFullKernel p,completeCodeCoherent r ∧ bareFromHistory r=p
  have hg : ∀ᵐ p ∂wholeBareLaw,Good p := by
    filter_upwards [halfFullKernel_owns_bare,halfFullKernel_coherent] with p hb hc
    exact hc.and hb
  have hm : MeasurableSet {p | Good p} := by
    have hM : MeasurableSet {z : WholeHalf×MarkedPath |
        completeCodeCoherent z.2 ∧ bareFromHistory z.2=z.1} :=
      ((completeCodeCoherent_measurable.comp measurable_snd).and
        ((bareFromHistory_measurable.comp measurable_snd).eq measurable_fst)).setOf
    have hK := halfFullKernel.measurable_kernel_prodMk_left hM.compl
    convert hK (measurableSet_singleton (0:ℝ≥0∞)) using 1
    ext p
    change (∀ᵐ r ∂halfFullKernel p,completeCodeCoherent r ∧ bareFromHistory r=p) ↔
      halfFullKernel p (Prod.mk p ⁻¹' {z : WholeHalf×MarkedPath |
        completeCodeCoherent z.2 ∧ bareFromHistory z.2=z.1}ᶜ)=0
    exact ae_iff
  filter_upwards [actualChildren_preserve_ae hm hg] with p hp
  have hCo : ∀ᵐ r ∂rawChildHistories p,∀ c,completeCodeCoherent (r c) ∧
    bareFromHistory (r c)=indexedPhysicalHalf p c := by
    rw [ae_all_iff]
    intro c
    exact (measurePreserving_eval (μ:=fun i : PhysicalChildIndex p =>
      halfFullKernel (indexedPhysicalHalf p i)) c).quasiMeasurePreserving.ae (hp c)
  filter_upwards [hCo] with r hr
  exact decodeActualChildren_assembled p r (fun c d => ((hr c).1 d).1.trans (hr c).2)

theorem cond_map_to_report {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {f : A→B} (hf : Measurable f) {T : Set B} (hT : MeasurableSet T) :
    ProbabilityTheory.cond (Measure.map f μ) T = Measure.map f (ProbabilityTheory.cond μ (f ⁻¹' T)) := by
  unfold ProbabilityTheory.cond
  rw [Measure.map_apply hf hT,Measure.map_smul _ hf.aemeasurable,Measure.restrict_map hf hT]

theorem actualHalf_cond_selected : ∀ᵐ p ∂wholeBareLaw,
    halfFullKernel p = Measure.map (assembledHalf p)
      (ProbabilityTheory.cond (rawChildHistories p) (keptChildHistories p)) := by
  filter_upwards [actualFullHalf_selectedChildren,actualFullHalf_compatibilityMass,goodBare_ae] with p h hK hp
  unfold ProbabilityTheory.cond
  rw [Measure.map_smul _ (assembledHalf_measurable p).aemeasurable,← assembledUnnormalized,h,hK,smul_smul]
  rw [ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr (visibleOneNormalizer_pos p hp)))
    ENNReal.ofReal_ne_top,one_smul]

def physicalChildBitRecord (p : WholeHalf) (r : MarkedPath) : PhysicalChildIndex p→Bool :=
    allChildWarningBits p (decodeActualChildren p r)

theorem physicalChildBitRecord_measurable (p : WholeHalf) : Measurable (physicalChildBitRecord p) :=
  (Measurable.of_eval (fun c : PhysicalChildIndex p => rootWarning_measurable.comp (measurable_pi_apply c))).comp
    (decodeActualChildren_measurable p)

theorem actualHalf_children_given_all_bits :
    ∀ᵐ p ∂wholeBareLaw,∀ b : PhysicalChildIndex p→Bool,
    (childBitArmSafe p b true ∨ childBitArmSafe p b false) →
    Measure.map (decodeActualChildren p) (ProbabilityTheory.cond (halfFullKernel p) (physicalChildBitRecord p ⁻¹' {b})) =
      Measure.pi (fun c : PhysicalChildIndex p =>
        ProbabilityTheory.cond (halfFullKernel (indexedPhysicalHalf p c)) (variableBitEvent (b c))) := by
  filter_upwards [actualHalf_cond_selected,decodeActualChildren_assembled_ae] with p hp hA
  intro b hb
  let K := keptChildHistories p
  let E := physicalChildBitRecord p ⁻¹' {b}
  let E₀ := allChildWarningBits p ⁻¹' {b}
  let μ := ProbabilityTheory.cond (rawChildHistories p) K
  have hE : MeasurableSet E := (measurableSet_singleton _).preimage (physicalChildBitRecord_measurable p)
  have hB : (assembledHalf p ⁻¹' E)=ᵐ[μ] E₀ := by
    filter_upwards [(cond_absolutelyContinuous (μ:=rawChildHistories p) (s:=K)).ae_le hA] with r hr
    change (allChildWarningBits p (decodeActualChildren p (assembledHalf p r))=b) ↔
      (allChildWarningBits p r=b)
    change decodeActualChildren p (assembledHalf p r) = r at hr
    rw [hr]
  have hCond : ProbabilityTheory.cond μ (assembledHalf p ⁻¹' E)= ProbabilityTheory.cond μ E₀ := by
    unfold ProbabilityTheory.cond
    rw [measure_congr hB,Measure.restrict_congr_set hB]
  change Measure.map (decodeActualChildren p) (ProbabilityTheory.cond (halfFullKernel p) E) = _
  rw [hp,cond_map_to_report _ (assembledHalf_measurable p) hE,hCond,
    Measure.map_map (decodeActualChildren_measurable p) (assembledHalf_measurable p)]
  have hA' : decodeActualChildren p ∘ assembledHalf p =ᵐ[ProbabilityTheory.cond μ E₀] id :=
    ((cond_absolutelyContinuous (μ:=μ) (s:=E₀)).trans
      (cond_absolutelyContinuous (μ:=rawChildHistories p) (s:=K))).ae_le hA
  rw [Measure.map_congr hA',Measure.map_id]
  exact true_legal_children_factor_after_bits p b hb

#print axioms actualHalf_cond_selected
#print axioms actualHalf_children_given_all_bits
end Response.SATModel.EnergyBridge
