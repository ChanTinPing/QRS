module

public import SATEnergyOrdinarySignedCutoff
public import SATEnergyProjectedWordSockets
public import SATEnergyWordPortDisintegrate
@[expose] public section

/-! Cutoff atoms at fixed retained words/addresses. The normalization
at a retained color is exact. Only high-degree singleton additions
can change the numerator, by at most the original degree tail. -/

noncomputable section
open scoped Classical ENNReal BigOperators Topology
open MeasureTheory Set Filter
namespace Response.SATModel.CensusReturn

open EnergyBridge

variable {X Y : Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y]

theorem split_short_word_atom_lower (μ : Measure (CountedReport X))
    (D : ℕ) (w : CountedReport X) (hD : w.1 ≤ D) :
    μ {w} ≤ splitLargeWordLaw μ D {w} := by
  let : MeasurableSingletonClass (CountedReport X) := countedReport_singleton
  have hS : MeasurableSet ({w} : Set (CountedReport X)) := measurableSet_singleton w
  unfold splitLargeWordLaw
  rw [Measure.bind_apply hS (splitLargeWord_measurable D).aemeasurable,
    ← lintegral_indicator_one hS]
  apply lintegral_mono
  intro q
  by_cases hq : q = w
  · subst q
    simp only [Set.indicator_of_mem (Set.mem_singleton w), Pi.one_apply,
      splitLargeWord,ite_eq_left hD,Measure.dirac_apply',hS]
    simp
  · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hq)]
    exact zero_le

/-- Degrees are not changed by a payload projection, including its tail. -/
theorem largeWordSocketBudget_project (μ : Measure (CountedReport X))
    {f : X → Y} (hf : Measurable f) (D : ℕ) :
    largeWordSocketBudget (Measure.map (rawRead f) μ) D = largeWordSocketBudget μ D := by
  have hM : Measurable (fun w : CountedReport Y => (w.1 : ℝ≥0∞)) :=
    (measurable_of_countable (fun d : ℕ => (d : ℝ≥0∞))).comp
      (measurable_of_sigma_components (fun _ => measurable_const))
  let S := {w : CountedReport Y | D < w.1}
  let T := {w : CountedReport X | D < w.1}
  let : MeasurableSingletonClass (CountedReport X) := countedReport_singleton
  let : MeasurableSingletonClass (CountedReport Y) := countedReport_singleton
  have hS : MeasurableSet S := (Set.to_countable S).measurableSet
  have hT : MeasurableSet T := (Set.to_countable T).measurableSet
  unfold largeWordSocketBudget
  change _ = ∫⁻ w : CountedReport X in T, (w.1 : ℝ≥0∞) ∂μ
  change (∫⁻ w : CountedReport Y in S, (w.1 : ℝ≥0∞) ∂Measure.map (rawRead f) μ) = _
  rw [← lintegral_indicator hS,lintegral_map (hM.indicator hS) (rawRead_meas hf),← lintegral_indicator hT]
  apply lintegral_congr
  intro w
  by_cases hw : D < w.1
  · rw [Set.indicator_of_mem (show rawRead f w ∈ S from hw),Set.indicator_of_mem (show w ∈ T from hw)]
    rfl
  · rw [Set.indicator_of_notMem (show rawRead f w ∉ S from hw),Set.indicator_of_notMem (show w ∉ T from hw)]

omit [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y] in
/-- The retained word is the only original word that projects to its
retained image whenever each of its literals has an unambiguous image. -/
theorem rawRead_preimage_retained_word {f g : X → Y} (w : CountedReport X)
    (h : ∀ i : Fin w.1, ∀ x, f x = g (w.2 i) ↔ x = w.2 i) :
    rawRead f ⁻¹' ({rawRead g w} : Set (CountedReport Y)) = {w} := by
  ext q
  change rawRead f q = rawRead g w ↔ q = w
  rcases w with ⟨b,wb⟩
  rcases q with ⟨a,qa⟩
  constructor
  · intro he
    have hab : a = b := congrArg Sigma.fst he
    subst a
    change Sigma.mk (β := fun n : ℕ => Fin n → Y) b (fun i => f (qa i)) =
      Sigma.mk (β := fun n : ℕ => Fin n → Y) b (fun i => g (wb i)) at he
    have hv := Sigma.mk.inj_iff.mp he
    have hf : (fun i => f (qa i)) = (fun i => g (wb i)) := eq_of_heq hv.2
    congr 1
    funext i
    exact (h i _).mp (congrFun hf i)
  · intro he
    rw [he]
    change Sigma.mk (β := fun n : ℕ => Fin n → Y) b (fun i => f (wb i)) =
      Sigma.mk (β := fun n : ℕ => Fin n → Y) b (fun i => g (wb i))
    congr 1
    funext i
    exact (h i _).mpr rfl


/-- For the actual clause law, degree is exactly three; hence the
generic family that splits both sides agrees with its uncut clause
side once the cutoff reaches three. -/
theorem splitLargeWordLaw_eq_of_ae_short (μ : Measure (CountedReport X))
    (D : ℕ) (hD : ∀ᵐ w ∂μ, w.1 ≤ D) : splitLargeWordLaw μ D = μ := by
  let : MeasurableSingletonClass (CountedReport X) := countedReport_singleton
  ext S hS
  unfold splitLargeWordLaw
  rw [Measure.bind_apply hS (splitLargeWord_measurable D).aemeasurable,← lintegral_indicator_one hS]
  apply lintegral_congr_ae
  filter_upwards [hD] with q hq
  rw [splitLargeWord,ite_eq_left hq,Measure.dirac_apply' _ hS]

end Response.SATModel.CensusReturn

#print axioms Response.SATModel.CensusReturn.split_short_word_atom_lower
#print axioms Response.SATModel.CensusReturn.largeWordSocketBudget_project
#print axioms Response.SATModel.CensusReturn.rawRead_preimage_retained_word

#print axioms Response.SATModel.CensusReturn.splitLargeWordLaw_eq_of_ae_short
