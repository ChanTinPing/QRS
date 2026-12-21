module

public import SATReverseActualSubtreeConceal
@[expose] public section

/-! The common sample for (5) is not an independent pair of
root fields. Across a specified named path it keeps every
off-path record and refreshes just the original terminal one.
The old and new conditional marginals are exact. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Set Filter ProbabilityTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def refreshSource {I X : Type} [Fintype I] [MeasurableSpace X]
    (μ : Measure X) (i : I) (o : Set (I→X)) (v : Set X) : Measure ((I→X)×X) :=
  ProbabilityTheory.cond ((Measure.pi (fun _ : I=>μ)).prod μ)
    ((o ∩ ((fun x : I→X=>x i) ⁻¹' v)) ×ˢ univ)

def refreshOraclePair {I X F : Type} (i : I) (f : (I→X)→F) (p : (I→X)×X) : F×F :=
  (f p.1,f (Function.update p.1 i p.2))

theorem refreshOraclePair_measurable {I X F : Type} [Fintype I] [MeasurableSpace X]
    [MeasurableSpace F] (i : I) {f : (I→X)→F} (hf : Measurable f) :
    Measurable (refreshOraclePair i f) := by
  have hM : Measurable (fun p : (I→X)×X => Function.update p.1 i p.2) := by
    apply Measurable.of_eval
    intro j
    by_cases h : j=i
    · subst j
      simpa only [Function.update_self] using
        (measurable_snd : Measurable (Prod.snd : (I→X)×X→X))
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply j).comp measurable_fst
  exact (hf.comp measurable_fst).prodMk (hf.comp hM)

theorem refreshOraclePair_exact {I X F : Type} [Fintype I] [MeasurableSpace X]
    [MeasurableSpace F] (μ : Measure X) [IsProbabilityMeasure μ]
    (i : I) {f : (I→X)→F} (hf : Measurable f) {outside : Set (I→X)} {oldRead : Set X}
    (hO : MeasurableSet outside) (hV : MeasurableSet oldRead)
    (hInvariant : ∀ p : (I→X)×X,Function.update p.1 i p.2∈outside ↔ p.1∈outside)
    (hAnchor : (Measure.pi (fun _ : I=>μ)) (outside ∩ ((fun x : I→X=>x i) ⁻¹' oldRead))≠0) :
    let C := (refreshSource μ i outside oldRead).map (refreshOraclePair i f)
    C.map Prod.fst =
      (ProbabilityTheory.cond (Measure.pi (fun _ : I=>μ))
        (outside ∩ ((fun x : I→X=>x i) ⁻¹' oldRead))).map f ∧
    C.map Prod.snd = (ProbabilityTheory.cond (Measure.pi (fun _ : I=>μ)) outside).map f := by
  let M := Measure.pi (fun _ : I=>μ)
  let A := outside ∩ ((fun x : I→X=>x i) ⁻¹' oldRead)
  let R := refreshSource μ i outside oldRead
  have hA : MeasurableSet A := hO.inter (hV.preimage (measurable_pi_apply i))
  have hOld : R=(ProbabilityTheory.cond M A).prod μ := by
    change ProbabilityTheory.cond (M.prod μ) (A×ˢuniv)=_
    rw [← cond_product_rect M μ hA MeasurableSet.univ,cond_univ]
  have hO' : M outside≠0 := by
    intro h
    apply hAnchor
    exact le_antisymm ((measure_mono Set.inter_subset_left).trans_eq h) bot_le
  have hV' : μ oldRead≠0 := by
    intro h
    have hEval : Measure.map (fun x : I→X=>x i) M=μ := by
      change Measure.map (Function.eval i) (Measure.pi (fun _ : I=>μ))=μ
      rw [Measure.pi_map_eval]
      simp
    have h0 : M ((fun x : I→X=>x i) ⁻¹' oldRead)=0 := by
      rw [← Measure.map_apply (measurable_pi_apply i) hV,hEval,h]
    apply hAnchor
    exact le_antisymm ((measure_mono Set.inter_subset_right).trans_eq h0) bot_le
  let _ : IsProbabilityMeasure (ProbabilityTheory.cond μ oldRead) := cond_isProbabilityMeasure hV'
  have hSwap : R.map (literalRefreshSwap i)=(ProbabilityTheory.cond M outside).prod (ProbabilityTheory.cond μ oldRead) :=
    literalRefreshSwap_condition μ i hO hV hInvariant
  have hSwapM := (literalRefreshSwap_preserving μ i).measurable
  have hRead := refreshOraclePair_measurable i hf
  constructor
  · rw [Measure.map_map measurable_fst hRead]
    change R.map ((f ∘ Prod.fst) : ((I→X)×X)→F)=(ProbabilityTheory.cond M A).map f
    rw [← Measure.map_map hf measurable_fst,hOld,Measure.map_fst_prod,measure_univ,one_smul]
  · rw [Measure.map_map measurable_snd hRead]
    change R.map (((f ∘ Prod.fst) ∘ literalRefreshSwap i) : ((I→X)×X)→F)=(ProbabilityTheory.cond M outside).map f
    rw [← Measure.map_map (hf.comp measurable_fst) hSwapM,hSwap,
      ← Measure.map_map hf measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]

#print axioms refreshOraclePair_exact
end Response.SATModel.ReverseReport
