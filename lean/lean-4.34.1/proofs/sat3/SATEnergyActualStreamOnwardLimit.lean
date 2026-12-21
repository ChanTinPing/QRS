module

public import SATEnergyNamedPhysicalOnwardBudget
public import SATEnergyActualFullPublicStream
@[expose] public section

/-! Transfer a small averaged full-label error to all outgoing sockets of
one actually reached word. This uses one shared signed stream law, not
a product assumption on outgoing colours; the sole degree requirement is
the genuine integrable square under the root word law. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter Set
namespace Response.SATModel.EnergyBridge

variable {Ω : Type} [MeasurableSpace Ω]

theorem physicalDegreeTail_vanishes (μ : Measure Ω) {L : Ω→ℕ} (hL : Measurable L)
    (hSq : (∫⁻ x,(L x:ℝ≥0∞)^2 ∂μ)≠∞) :
    Tendsto (fun K : ℕ => ∫⁻ x in {x | K<L x},(L x:ℝ≥0∞)^2 ∂μ) atTop (𝓝 0) := by
  let f := fun x : Ω=>(L x:ℝ≥0∞)^2
  let M := μ.withDensity f
  let S := fun K : ℕ=>{x | K<L x}
  have hS (K : ℕ) : MeasurableSet (S K) := by
    change MeasurableSet (L ⁻¹' {k : ℕ | K < k})
    exact hL (Set.to_countable {k : ℕ | K < k}).measurableSet
  have hA : Antitone S := fun _ _ h _ hm=>h.trans_lt hm
  have hFinite : M (S 0)≠∞ := by
    let _ := isFiniteMeasure_withDensity hSq
    exact measure_ne_top M _
  have hEmpty : (⋂ K,S K)=∅ := by
    ext x
    simp only [Set.mem_iInter,Set.mem_empty_iff_false]
    exact iff_false_intro (fun h=>lt_irrefl (L x) (h (L x)))
  have H := tendsto_measure_iInter_atTop (μ:=M) (fun K=>(hS K).nullMeasurableSet) hA ⟨0,hFinite⟩
  rw [hEmpty,measure_empty] at H
  exact H.congr (fun K=> withDensity_apply f (hS K))

theorem physicalOnward_vanishes (μ : Measure Ω) {L : Ω→ℕ} (hL : Measurable L)
    (hSq : (∫⁻ x,(L x:ℝ≥0∞)^2 ∂μ)≠∞) (f : ℕ→Ω×ℕ→ℝ≥0∞)
    (hF : ∀ n,Measurable (f n)) (h1 : ∀ n w,f n w≤1)
    (h0 : Tendsto (fun n=>∫⁻ p,f n p ∂namedPhysicalPorts μ L) atTop (𝓝 0)) :
    Tendsto (fun n=>∫⁻ p,addressedOnward L (f n) p ∂namedPhysicalPorts μ L) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hh : 0<ε/2 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨K,hK⟩ := ((ENNReal.tendsto_nhds_zero.mp (physicalDegreeTail_vanishes μ hL hSq)) _ hh).exists
  have hM : Tendsto (fun n=>(K:ℝ≥0∞)*(∫⁻ p,f n p ∂namedPhysicalPorts μ L)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (ENNReal.Tendsto.const_mul h0 (Or.inr (by simp : (K:ℝ≥0∞)≠∞)))
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hM _ hh] with n hn
  exact (addressedOnward_paid μ hL K (hF n) (h1 n)).trans
    ((add_le_add hn hK).trans (by simp [ENNReal.add_halves]))

theorem actualVariableDegree_sq_finite :
    (∫⁻ w,(actualVariableDegree w:ℝ≥0∞)^2 ∂rootedVariableMarkedLaw)≠∞ := by
  let f := fun w : WholeStar => (bareStarDegree w:ℝ≥0∞)^2
  have h : Measurable f := by
    unfold f bareStarDegree
    have hm : Measurable (fun w : WholeStar=>w.1.1+w.2.1) :=
      (countedDegreeNat_measurable.comp measurable_fst).add (countedDegreeNat_measurable.comp measurable_snd)
    exact (measurable_of_countable (fun n : ℕ=>(n:ℝ≥0∞)^2)).comp hm
  have he (w : RootVariableWorld) : (actualVariableDegree w:ℝ≥0∞)^2=f w.1 := by
    simp only [actualVariableDegree,originalSignArm,Bool.false_eq_true,ite_false,ite_true,f,bareStarDegree,add_comm]
  simp_rw [he]
  rw [← lintegral_map h measurable_fst,rootedVariableMarkedLaw_bare]
  exact bareStar_degree_sq_finite

theorem actualVariableOnward_small (ε : ℕ→SignedLiteralStream→ℝ≥0∞) (hε : ∀ n,Measurable (ε n))
    (h1 : ∀ n x,ε n x≤1)
    (h0 : Tendsto (fun n=>∫⁻ p,ε n (actualClauseNamedStream p) ∂actualClauseNamedWorldLaw) atTop (𝓝 0)) :
    Tendsto (fun n=>∫⁻ p,addressedOnward actualVariableDegree (ε n ∘ actualVariableNamedStream) p
      ∂actualVariableNamedWorldLaw) atTop (𝓝 0) := by
  apply physicalOnward_vanishes rootedVariableMarkedLaw actualVariableDegree_measurable
    actualVariableDegree_sq_finite _ (fun n=>(hε n).comp actualVariableNamedStream_measurable)
    (fun n p=>h1 n (actualVariableNamedStream p))
  refine h0.congr (fun n=>?_ )
  change (∫⁻ p,ε n (actualClauseNamedStream p) ∂actualClauseNamedWorldLaw)=
    (∫⁻ p,ε n (actualVariableNamedStream p) ∂actualVariableNamedWorldLaw)
  rw [← lintegral_map (hε n) actualClauseNamedStream_measurable,
    ← lintegral_map (hε n) actualVariableNamedStream_measurable,actualNamedWorld_shared_stream]

#print axioms actualVariableDegree_sq_finite
#print axioms actualVariableOnward_small
end Response.SATModel.EnergyBridge
