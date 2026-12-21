module

public import SATEnergyEntropyLimit
public import SATEnergyFullBareShapeDecoder
public import Mathlib.MeasureTheory.Function.FactorsThrough
@[expose] public section

/-! Change conditioning from the countable tower of bare shape
reads to the actual whole field at a socket. -/
noncomputable section
open scoped Classical Topology MeasureTheory ENNReal
open MeasureTheory Filter
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge

theorem decode_cond {Ω A B : Type} [mΩ : MeasurableSpace Ω] [mA : MeasurableSpace A]
    [mB : MeasurableSpace B] (μ : Measure Ω) [IsFiniteMeasure μ]
    {a : Ω → A} {b : Ω → B} {u : A → B} {v : B → A}
    (ha : Measurable a) (hu : Measurable u) (hv : Measurable v)
    (he : u ∘ a = b) (hf : (v ∘ b) =ᵐ[μ] a) (f : Ω → ℝ) :
    μ[f | mB.comap b] =ᵐ[μ] μ[f | mA.comap a] := by
  have hm : mB.comap b ≤ mA.comap a := by
    rw [← he, ←MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hu.comap_le
  have hs : StronglyMeasurable[mA.comap a] (μ[f | mA.comap a]) := stronglyMeasurable_condExp
  obtain ⟨g,hg,h⟩ := hs.exists_eq_measurable_comp
  have hi : AEStronglyMeasurable[mB.comap b] (μ[f | mA.comap a]) μ := by
    rw [h]
    refine ⟨g ∘ v ∘ b, hg.comp_measurable (hv.comp (Measurable.of_comap_le le_rfl)), ?_⟩
    filter_upwards [hf] with x hx using congrArg g hx.symm
  exact (condExp_condExp_of_le hm ha.comap_le).symm.trans
    (condExp_of_aestronglyMeasurable' (hm.trans ha.comap_le) hi integrable_condExp)

abbrev PrefixTower := (n : ℕ) → BareCodes n

def nestedBare (p : BareTriple) : PrefixTower := fun _ i =>
  (literalBareStream p.1 i.val,literalBareStream p.2.1 i.val,literalBareStream p.2.2 i.val)

theorem nestedBare_meas : Measurable nestedBare := by
  apply Measurable.of_eval
  intro n
  apply Measurable.of_eval
  intro i
  have h := (measurable_pi_apply i.val).comp literalBareStream_measurable
  exact (h.comp measurable_fst).prodMk
    ((h.comp (measurable_fst.comp measurable_snd)).prodMk
      (h.comp (measurable_snd.comp measurable_snd)))

theorem tower_decoder : ∃ v : PrefixTower → BareTriple, Measurable v ∧
    (v ∘ nestedBare) =ᵐ[clauseBareLaw] id := by
  obtain ⟨g,hg,he⟩ := actual_whole_bare_shape_decoder
  let diag := fun z : PrefixTower => fun n : ℕ => z n (Fin.last n)
  let v := fun z : PrefixTower => (g (fun n => (diag z n).1),
    g (fun n => (diag z n).2.1),g (fun n => (diag z n).2.2))
  have hm (n : ℕ) : Measurable (fun z => diag z n) :=
    (measurable_pi_apply (Fin.last n)).comp (measurable_pi_apply n)
  refine ⟨v,(hg.comp (Measurable.of_eval fun n => (hm n).fst)).prodMk
    ((hg.comp (Measurable.of_eval fun n => (hm n).snd.fst)).prodMk
     (hg.comp (Measurable.of_eval fun n => (hm n).snd.snd))),?_⟩
  have hh : ∀ᵐ w ∂(wholeBareLaw.prod wholeBareLaw),
      g (literalBareStream w.1) = w.1 ∧ g (literalBareStream w.2) = w.2 :=
    (Measure.quasiMeasurePreserving_fst.ae he).and (Measure.quasiMeasurePreserving_snd.ae he)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_snd.ae hh] with w h₁ h₂
  exact Prod.ext h₁ (Prod.ext h₂.1 h₂.2)

abbrev wholeEdge := (inferInstance : MeasurableSpace BareTriple).comap
  (Prod.fst : LiteralEdgeWorld → BareTriple)

theorem edge_onto_bare (f : LiteralEdgeWorld → ℝ) :
    rootedClauseWarningLaw[f | (⨆ n, bareFilter n)] =ᵐ[rootedClauseWarningLaw]
    rootedClauseWarningLaw[f | wholeEdge] := by
  let _ : IsProbabilityMeasure rootedClauseWarningLaw := ⟨by
    have h := congrArg (fun μ : Measure BareTriple => μ Set.univ) rootedClauseBare_preserved
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ] at h
    exact h.trans (show clauseBareLaw Set.univ=1 from measure_univ)⟩
  obtain ⟨v,hv,he⟩ := tower_decoder
  rw [←rootedClauseBare_preserved] at he
  have h : ∀ᵐ w ∂rootedClauseWarningLaw, v (nestedBare w.1) = w.1 :=
    ae_of_ae_map measurable_fst.aemeasurable he
  unfold bareFilter
  rw [countableReadFiltration_full]
  exact decode_cond rootedClauseWarningLaw measurable_fst nestedBare_meas hv rfl h f

theorem edge_entropy_recovered :
    Tendsto (fun n => H rootedClauseWarningLaw
      (Prediction.predict rootedClauseWarningLaw colour (bareFilter n))) atTop
      (𝓝 (H rootedClauseWarningLaw
        (Prediction.predict rootedClauseWarningLaw colour wholeEdge))) := by
  have eq : H rootedClauseWarningLaw
      (Prediction.predict rootedClauseWarningLaw colour (⨆ n, bareFilter n)) =
      H rootedClauseWarningLaw (Prediction.predict rootedClauseWarningLaw colour wholeEdge) := by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr fun i => edge_onto_bare (colour i)] with w h
    exact congrArg hrow (funext h)
  rw [←eq]
  exact edge_four_state

#print axioms edge_entropy_recovered
end Response.SATModel.ReverseReport.Cavity
