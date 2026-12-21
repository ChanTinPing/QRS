module

public import SATEnergyWordPortContinuation
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
@[expose] public section

/-! Exact two ways to see one marked word: weight every physical
occurrence and read its label, or draw the incoming label from the
unbiased socket law and then sample its named-entry word conditionally.
Coarsening the word retains the very same entry, including multiplicity. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory ProbabilityTheory Set
namespace Response.SATModel.EnergyBridge

variable {X Y : Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y]

theorem atWordPort_integral_word (ν : Measure (CountedReport X)) (f : AtWordPort X→ℝ≥0∞) :
    (∫⁻ p,f p ∂atWordPortLaw ν) = ∫⁻ w,∑ i : Fin w.1,f ⟨w,i⟩ ∂ν := by
  let _ : MeasurableSingletonClass (CountedReport X) := countedReport_singleton
  let g := fun w : CountedReport X=>∑ i : Fin w.1,f ⟨w,i⟩
  have hf : Measurable f := measurable_of_countable _
  have hg : Measurable g := measurable_of_countable _
  unfold atWordPortLaw
  rw [lintegral_sum_measure,← (wordPortEquiv X).tsum_eq,(_root_.tsum_sigma' (α := ENNReal))]
  change (∑' w : CountedReport X,∑' i : Fin w.1,
    ∫⁻ p,f p ∂(ν {w} • Measure.dirac ⟨w,i⟩)) = _
  simp_rw [lintegral_smul_measure,lintegral_dirac' _ hf,smul_eq_mul,tsum_fintype,← Finset.mul_sum]
  change (∑' w : CountedReport X,ν {w}*g w) = ∫⁻ w,g w ∂ν
  conv_rhs => rw [← Measure.sum_smul_dirac ν,lintegral_sum_measure]
  simp_rw [lintegral_smul_measure,lintegral_dirac' _ hg,smul_eq_mul]

def projectWordPort (f : X→Y) (p : AtWordPort X) : AtWordPort Y :=
  ⟨rawRead f p.1,p.2⟩

theorem projectWordPort_law {f : X→Y} (hf : Measurable f) (ν : Measure (CountedReport X)) :
    Measure.map (projectWordPort f) (atWordPortLaw ν) = atWordPortLaw (Measure.map (rawRead f) ν) := by
  ext U hU
  let _ : MeasurableSingletonClass (CountedReport Y) := countedReport_singleton
  let g : AtWordPort Y→ℝ≥0∞ := U.indicator 1
  have hg : Measurable g := measurable_const.indicator hU
  rw [← lintegral_indicator_one hU,lintegral_map hg (measurable_of_countable _)]
  have hR : (∫⁻ p,g p ∂atWordPortLaw (Measure.map (rawRead f) ν)) =
      atWordPortLaw (Measure.map (rawRead f) ν) U := lintegral_indicator_one hU
  rw [← hR,atWordPort_integral_word,atWordPort_integral_word,
    lintegral_map (measurable_of_countable _) (rawRead_meas hf)]
  rfl

theorem markContinuation_joint (ν : Measure (CountedReport X)) [IsFiniteMeasure (wordSocketLaw ν)] :
    (wordSocketLaw ν) ⊗ₘ markContinuationKernel ν =
      Measure.map (fun p : AtWordPort X => (atPortLabel p,p)) (atWordPortLaw ν) := by
  let _ : IsMarkovKernel (markContinuationKernel ν) := markContinuation_isMarkov ν
  apply Measure.ext_of_singleton
  rintro ⟨a,p⟩
  have hS : ({(a,p)} : Set (X×AtWordPort X))={a} ×ˢ {p} := by
    ext q
    simp [Prod.ext_iff]
  have hM : Measurable (fun q : AtWordPort X => (atPortLabel q,q)) := measurable_of_countable _
  rw [hS,Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
    Measure.map_apply hM ((measurableSet_singleton _).prod (measurableSet_singleton _))]
  have hI : (∫⁻ x in {a}, markContinuationKernel ν x {p} ∂wordSocketLaw ν) =
      (wordSocketLaw ν) {a}*(markContinuation ν a {p}) := by
    rw [Measure.restrict_singleton,lintegral_smul_measure,
      lintegral_dirac' _ ((markContinuationKernel ν).measurable_coe (measurableSet_singleton _)),smul_eq_mul]
    rfl
  rw [hI]
  have he : (fun q : AtWordPort X => (atPortLabel q,q)) ⁻¹' ({a} ×ˢ {p}) =
      if atPortLabel p=a then {p} else ∅ := by
    ext q
    simp only [Set.mem_preimage,Set.mem_prod,Set.mem_singleton_iff]
    by_cases hp : atPortLabel p=a
    · rw [ite_eq_left hp]
      exact ⟨fun h=>h.2,fun h=>⟨h.symm ▸ hp,h⟩⟩
    · rw [ite_eq_right hp]
      exact ⟨fun h=>hp (h.2 ▸ h.1),False.elim⟩
  have hpMass : atWordPortLaw ν {p} ≤ (wordSocketLaw ν) {atPortLabel p} := by
    rw [← atWordPort_fiber]
    exact measure_mono (Set.singleton_subset_iff.mpr rfl)
  rw [he]
  by_cases ha : (wordSocketLaw ν) {a}=0
  · rw [ha,zero_mul]
    by_cases hp : atPortLabel p=a
    · rw [hp,ha] at hpMass
      rw [ite_eq_left hp,le_antisymm hpMass bot_le]
    · rw [ite_eq_right hp,measure_empty]
  · rw [markContinuation_mass ν a ha p]
    by_cases hp : atPortLabel p=a
    · simp only [hp,ite_true,atWordPort_singleton]
      rw [div_eq_mul_inv,mul_left_comm,ENNReal.mul_inv_cancel ha (measure_ne_top _ _),mul_one]
    · rw [ite_eq_right hp,ite_eq_right hp,measure_empty,mul_zero]

#print axioms atWordPort_integral_word
#print axioms projectWordPort_law
#print axioms markContinuation_joint
end Response.SATModel.EnergyBridge
