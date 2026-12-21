module

public import SATEnergyMeasurableTapeWeights
public import SATEnergyMeasurableReportJoin
@[expose] public section

/-!
# The genuine joint random Poisson bare tree and its BP warnings

This joins the literal bare law to its actual conditional finite BP
laws. There is one normalized measurable law on a single history
space. Its bare environment is the same at all depths and at each
depth the marked window is the physically constructed compatible
law, not an unconstrained collection of marginals.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Finset Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.EnergyBridge

instance addressCodeDiscrete : DiscreteMeasurableSpace TrueAddressCode :=
  ⟨fun s => (Set.to_countable s).measurableSet⟩

def goodBare (p : WholeHalf) : Prop := windowCoherent p ∧ halfInterior p

theorem goodBare_measurable : MeasurableSet {p | goodBare p} := by
  change MeasurableSet ({p : WholeHalf | windowCoherent p} ∩ {p : WholeHalf | halfInterior p})
  refine windowCoherent_measurable.inter ?_
  change MeasurableSet {p : WholeHalf | ∀ a : TapeAddress,((walkHalves p a) 0).val < 1}
  rw [measurableSet_setOfPred]
  apply Measurable.forall
  intro a
  rw [← measurableSet_setOfPred]
  have hf : Measurable (fun p : WholeHalf => ((walkHalves p a) 0).val) :=
    measurable_subtypeVal.comp ((measurable_pi_apply 0).comp (walkHalves_measurable a))
  exact measurableSet_lt hf measurable_const

theorem goodBare_ae : ∀ᵐ p ∂wholeBareLaw,goodBare p :=
  wholeBareLaw_coherent.and wholeBare_every_address_interior

def writeTapeCode (d : ℕ) (p : WholeHalf) (v : TapeRecord d p) : TrueAddressCode :=
  tapeCode d p v.data

def exactEncodedLaw (d : ℕ) (p : WholeHalf) : Measure TrueAddressCode :=
  Measure.map (writeTapeCode d p) (physicalTapeMeasure p d)

instance (d : ℕ) (p : WholeHalf) : IsProbabilityMeasure (exactEncodedLaw d p) := by
  constructor
  unfold exactEncodedLaw
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ]
  simp

theorem exactEncodedLaw_atom (d : ℕ) (p : WholeHalf) (S : TrueAddressCode) (hp : goodBare p) :
    exactEncodedLaw d p {S} =
      if S ⊆ boundedAddresses d p then ENNReal.ofReal (codedEntry d p S) else 0 := by
  unfold exactEncodedLaw physicalTapeMeasure
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),probeMeasure_apply]
  unfold codeTapeLaw
  rw [avg_push]
  simp only [Set.mem_preimage,Set.mem_singleton_iff,writeTapeCode]
  by_cases hs : S ⊆ boundedAddresses d p
  · rw [ite_eq_left hs,codedEntry_is_actual_weight _ _ _ hp.1 hp.2]
    have he (v : PhysicalTape d p) : tapeCode d p v = S ↔ v = decodeTape d p S := by
      constructor
      · intro hv
        rw [← hv,decodeTape_code]
      · rintro rfl
        rw [tapeCode_decode,inter_eq_right.mpr hs]
    simp [he,Probe.avg,mul_ite]
  · rw [ite_eq_right hs]
    have he (v : PhysicalTape d p) : ¬tapeCode d p v = S := by
      rintro rfl
      exact hs (filter_subset _ _)
    simp [he]

theorem exactEncodedLaw_project (d : ℕ) (p : WholeHalf) (hp : goodBare p) :
    Measure.map (trimAddressCode d) (exactEncodedLaw (d+1) p) = exactEncodedLaw d p := by
  unfold exactEncodedLaw physicalTapeMeasure
  have he : trimAddressCode d ∘ writeTapeCode (d+1) p =
      writeTapeCode d p ∘ dropTapeRecord d p :=
    funext (fun v => (tapeCode_drop d p v.data).symm)
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,he,
    ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    probeMeasure_push,codeTapeLaw_drop d p hp.1 hp.2]

def implementedWordWeight (d : ℕ) (p : WholeHalf) (S : TrueAddressCode) : ℝ≥0∞ :=
  if goodBare p then
    if S ⊆ boundedAddresses d p then ENNReal.ofReal (codedEntry d p S) else 0
  else if S = ∅ then 1 else 0

theorem implementedWordWeight_measurable (d : ℕ) (S : TrueAddressCode) :
    Measurable (fun p => implementedWordWeight d p S) := by
  have hm : MeasurableSet {p | S ⊆ boundedAddresses d p} :=
    (Measurable.of_discrete (f := (fun T : TrueAddressCode => S ⊆ T)).comp
      (boundedAddresses_measurable d)).setOf
  exact Measurable.ite goodBare_measurable
    (Measurable.ite hm (codedEntry_measurable d S).ennreal_ofReal measurable_const) measurable_const

def implementedConditional (d : ℕ) (p : WholeHalf) : Measure TrueAddressCode :=
  if goodBare p then exactEncodedLaw d p else Measure.dirac ∅

instance (d : ℕ) (p : WholeHalf) : IsProbabilityMeasure (implementedConditional d p) := by
  unfold implementedConditional
  split <;> infer_instance

theorem implementedConditional_atom (d : ℕ) (p : WholeHalf) (S : TrueAddressCode) :
    implementedConditional d p {S} = implementedWordWeight d p S := by
  by_cases hp : goodBare p
  · simpa [implementedConditional,implementedWordWeight,hp] using exactEncodedLaw_atom d p S hp
  · simp [implementedConditional,implementedWordWeight,hp,Set.indicator,eq_comm]

theorem implementedConditional_project (d : ℕ) (p : WholeHalf) :
    Measure.map (trimAddressCode d) (implementedConditional (d+1) p) = implementedConditional d p := by
  by_cases hp : goodBare p
  · simpa [implementedConditional,hp] using exactEncodedLaw_project d p hp
  · simp [implementedConditional,hp,Measurable.of_discrete,trimAddressCode]

def actualTapeSpec : CountableTapeSpec WholeHalf TrueAddressCode where
  weight := implementedWordWeight
  trim d _ := trimAddressCode d
  weight_meas := implementedWordWeight_measurable
  mass_one d p := by
    simp_rw [← implementedConditional_atom]
    simpa only [Set.indicator_univ,measure_univ] using
      (implementedConditional d p).tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
  trim_meas d := (Measurable.of_discrete (f := trimAddressCode d)).comp measurable_snd
  project d p S := by
    simp_rw [← implementedConditional_atom]
    have h := (implementedConditional (d+1) p).tsum_indicator_apply_singleton
      (trimAddressCode d ⁻¹' {S}) ((measurableSet_singleton S).preimage Measurable.of_discrete)
    simpa only [Set.indicator_apply,Set.mem_preimage,Set.mem_singleton_iff,
      ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton S),
      implementedConditional_project] using h

theorem actualTapeSpec_exact (d : ℕ) (p : WholeHalf) (hp : goodBare p) :
    actualTapeSpec.conditionalTape d p = exactEncodedLaw d p := by
  apply Measure.ext_of_singleton
  intro S
  rw [CountableTapeSpec.conditionalTape_atom]
  change implementedWordWeight d p S = _
  simpa [implementedWordWeight,hp] using (exactEncodedLaw_atom d p S hp).symm

def jointBareWarningLaw : Measure (ℕ → WholeHalf × TrueAddressCode) :=
  actualTapeSpec.observedWhole wholeBareLaw

theorem jointBareWarningLaw_window (d : ℕ) :
    Measure.map (fun p : ℕ → WholeHalf × TrueAddressCode => p d) jointBareWarningLaw =
      wholeBareLaw ⊗ₘ actualTapeSpec.conditionalTape d :=
  actualTapeSpec.observedWhole_window wholeBareLaw d

theorem jointBareWarningLaw_preserves_bare (d : ℕ) :
    Measure.map (fun p : ℕ → WholeHalf × TrueAddressCode => (p d).1) jointBareWarningLaw =
      wholeBareLaw := by
  let f := fun p : ℕ → WholeHalf × TrueAddressCode => p d
  change Measure.map (Prod.fst ∘ f) jointBareWarningLaw = _
  rw [← Measure.map_map measurable_fst (measurable_pi_apply d),jointBareWarningLaw_window]
  exact Measure.fst_compProd wholeBareLaw (actualTapeSpec.conditionalTape d)

theorem jointBareWarningLaw_coherent :
    ∀ᵐ p ∂jointBareWarningLaw,∀ d,
      (p d).1 = (p 0).1 ∧ (p d).2 = trimAddressCode d (p (d+1)).2 := by
  filter_upwards [actualTapeSpec.observedWhole_same_environment wholeBareLaw,
    actualTapeSpec.observedWhole_cohere wholeBareLaw] with p hBare hTape
  exact fun d => ⟨hBare d,congrArg Prod.snd (hTape d)⟩

#print axioms goodBare_ae
#print axioms exactEncodedLaw_atom
#print axioms actualTapeSpec_exact
#print axioms jointBareWarningLaw_window
#print axioms jointBareWarningLaw_preserves_bare
#print axioms jointBareWarningLaw_coherent
end Response.SATModel.EnergyBridge