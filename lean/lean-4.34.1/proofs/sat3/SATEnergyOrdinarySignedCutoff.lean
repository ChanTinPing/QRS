module

public import SATEnergySplitHighDegreeWords
public import SATEnergyWholeStar
public import Response.SATModel.Clock
@[expose] public section

/-! In the actual finite degree cutoff, long variable words contribute only their
individual singleton ports; deleting isolated words cannot increase any count.
This supplies the one-sided signed-census input to the ordinary entropy bill. -/

noncomputable section
open scoped Classical ENNReal BigOperators Topology
open MeasureTheory Set Finset Filter
namespace Response.SATModel.CensusReturn

open EnergyBridge
variable {X : Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]

/-- On events containing no singleton word, splitting is exactly restriction to
the short words. -/
theorem split_word_measure_no_singletons (ν : Measure (CountedReport X)) (D : ℕ)
    {S : Set (CountedReport X)} (hS : MeasurableSet S)
    (hs : ∀ x : X, singletonPortWord x ∉ S) :
    splitLargeWordLaw ν D S = ν (S ∩ {w : CountedReport X | w.1 ≤ D}) := by
  let A := S ∩ {w : CountedReport X | w.1 ≤ D}
  let _ : MeasurableSingletonClass (CountedReport X) := countedReport_singleton
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  unfold splitLargeWordLaw
  rw [Measure.bind_apply hS (splitLargeWord_measurable D).aemeasurable]
  change _ = ν A
  rw [← lintegral_indicator_one (μ := ν) hA]
  apply lintegral_congr
  intro w
  unfold splitLargeWord
  by_cases hw : w.1 ≤ D
  · rw [ite_eq_left hw, Measure.dirac_apply' w hS]
    by_cases h : w ∈ S <;> simp [A, hw, h, Set.indicator]
  · rw [ite_eq_right hw, Measure.sum_apply _ hS, Set.indicator_of_notMem (show w ∉ A from fun h => hw h.2)]
    simp [Measure.dirac_apply', hS, hs, Set.indicator]

/-- The total size-biased tail bounds any exceptional singleton event increase. -/
theorem split_word_measure_le_paid (ν : Measure (CountedReport X)) (D : ℕ)
    {S : Set (CountedReport X)} (hS : MeasurableSet S) :
    splitLargeWordLaw ν D S ≤ ν S + largeWordSocketBudget ν D := by
  let H := {w : CountedReport X | D < w.1}
  let _ : MeasurableSingletonClass (CountedReport X) := countedReport_singleton
  have hH : MeasurableSet H := (Set.to_countable H).measurableSet
  unfold splitLargeWordLaw largeWordSocketBudget
  rw [Measure.bind_apply hS (splitLargeWord_measurable D).aemeasurable,
    ← lintegral_indicator_one (μ := ν) hS, ← lintegral_indicator (μ := ν) hH,
    ← lintegral_add_left (f := S.indicator (1 : CountedReport X → ℝ≥0∞)) (measurable_const.indicator hS)]
  apply lintegral_mono
  intro w
  change splitLargeWord D w S ≤ S.indicator 1 w + H.indicator (fun u => (u.1:ℝ≥0∞)) w
  by_cases hw : w.1 ≤ D
  · simp [splitLargeWord, hw, Measure.dirac_apply', hS, H, not_lt.mpr hw]
  · have hm : splitLargeWord D w S ≤ splitLargeWord D w Set.univ :=
      measure_mono (Set.subset_univ _)
    rw [splitLargeWord_count, ite_eq_right hw] at hm
    rw [Set.indicator_of_mem (show w ∈ H from lt_of_not_ge hw)]
    exact hm.trans (le_add_left (le_refl _))

omit [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] in
def signedProfile (s : X → Bool) (w : CountedReport X) (b : Bool) : ℕ :=
  (univ.filter (fun i : Fin w.1 => s (w.2 i) = b)).card

def singletonSign (b : Bool) (c : Bool) : ℕ := if b = c then 1 else 0

omit [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] in
theorem signedProfile_singleton (s : X → Bool) (x : X) :
    signedProfile s (singletonPortWord x) = singletonSign (s x) := by
  funext b
  by_cases h : s x = b
  · simp only [signedProfile, singletonPortWord, singletonSign, h, Finset.filter_true, ite_true]
    change #(Finset.univ : Finset (Fin 1)) = 1
    simp
  · simp [signedProfile, singletonPortWord, singletonSign, h]

omit [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] in
theorem signedProfile_total (s : X → Bool) (w : CountedReport X) :
    signedProfile s w false + signedProfile s w true = w.1 := by
  unfold signedProfile
  have hh : (fun i : Fin w.1 => s (w.2 i) = true) = (fun i => ¬s (w.2 i) = false) := by
    funext i; cases s (w.2 i) <;> simp
  simp only [hh, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- Any deletion after splitting, in particular deletion only of isolates,
still has no increased non-singleton signed-count profile. -/
theorem cutoff_signed_profile_gain (s : X → Bool) (ν τ : Measure (CountedReport X))
    (D : ℕ) (hτ : τ ≤ splitLargeWordLaw ν D) (k : Bool → ℕ) :
    τ {w | signedProfile s w = k} ≤ ν {w | signedProfile s w = k} +
      (if ∃ b, k = singletonSign b then largeWordSocketBudget ν D else 0) := by
  let S := {w : CountedReport X | signedProfile s w = k}
  let _ : MeasurableSingletonClass (CountedReport X) := countedReport_singleton
  have hS : MeasurableSet S := (Set.to_countable S).measurableSet
  change τ S ≤ _
  apply (hτ S).trans
  by_cases h : ∃ b, k = singletonSign b
  · simp only [ite_eq_left h]
    exact split_word_measure_le_paid ν D hS
  · simp only [ite_eq_right h, add_zero]
    have hs (x : X) : singletonPortWord x ∉ S := by
      intro hx
      exact h ⟨s x, (show signedProfile s (singletonPortWord x) = k from hx).symm.trans
        (signedProfile_singleton s x)⟩
    rw [split_word_measure_no_singletons ν D hS hs]
    exact measure_mono Set.inter_subset_left


theorem split_word_measure_total_ge (ν : Measure (CountedReport X)) (D : ℕ) :
    ν Set.univ ≤ splitLargeWordLaw ν D Set.univ := by
  unfold splitLargeWordLaw
  rw [Measure.bind_apply MeasurableSet.univ (splitLargeWord_measurable D).aemeasurable,
    ← lintegral_one]
  apply lintegral_mono
  intro w
  change 1 ≤ splitLargeWord D w Set.univ
  rw [splitLargeWord_count]
  split
  · exact le_rfl
  · rename_i h
    exact_mod_cast (Nat.succ_le_of_lt ((Nat.zero_le D).trans_lt (lt_of_not_ge h)))

/-- Real-valued upper bound suitable for the finite entropy inequality. -/
theorem cutoff_signed_profile_gain_toReal (s : X → Bool)
    (ν τ : Measure (CountedReport X)) [IsFiniteMeasure ν]
    (D : ℕ) (hτ : τ ≤ splitLargeWordLaw ν D) (k : Bool → ℕ)
    (hD : largeWordSocketBudget ν D ≠ ∞) :
    (τ {w | signedProfile s w = k}).toReal ≤ (ν {w | signedProfile s w = k}).toReal +
      (if ∃ b, k = singletonSign b then (largeWordSocketBudget ν D).toReal else 0) := by
  let S := {w : CountedReport X | signedProfile s w = k}
  change (τ S).toReal ≤ (ν S).toReal + _
  have hν : ν S ≠ ∞ := measure_ne_top ν S
  have hl := cutoff_signed_profile_gain s ν τ D hτ k
  by_cases h : ∃ b, k = singletonSign b
  · simp only [ite_eq_left h] at hl ⊢
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hν,hD⟩) hl).trans_eq
      (ENNReal.toReal_add hν hD)
  · simp only [ite_eq_right h, add_zero] at hl ⊢
    exact ENNReal.toReal_mono hν hl

section PoissonReference

variable {Y : Type} [MeasurableSpace Y]

theorem degree_atom_measurable (k : ℕ) :
    MeasurableSet {w : CountedReport Y | w.1 = k} := by
  have hm : Measurable (fun w : CountedReport Y => w.1) :=
    measurable_of_sigma_components (fun _ => measurable_const)
  exact (measurableSet_singleton k).preimage hm

theorem arityLayer_degree_mass (μ : ProbabilityMeasure Y) (j k : ℕ) :
    (arityLayer μ j).toMeasure {w | w.1 = k} = if j = k then 1 else 0 := by
  change Measure.map (Sigma.mk (β := fun n : ℕ => Fin n → Y) j) (piReport μ.toMeasure j)
    {w | w.1 = k} = _
  rw [Measure.map_apply (measurable_sigma_mk_of j) (degree_atom_measurable k)]
  by_cases h : j = k <;> simp [h]

theorem countedPoisson_degree_mass (μ : ProbabilityMeasure Y) {r : ℝ}
    (hr : 0 ≤ r) (k : ℕ) :
    (countedPoisson r μ).toMeasure {w | w.1 = k} =
      ENNReal.ofReal (poissonWeight r k) := by
  change Measure.sum (fun j => ENNReal.ofReal (Response.ER.poissonMass (max r 0) j) •
    (arityLayer μ j).toMeasure) {w | w.1 = k} = _
  rw [Measure.sum_apply _ (degree_atom_measurable k)]
  simp_rw [_root_.smul_apply, arityLayer_degree_mass, max_eq_left hr]
  rw [tsum_eq_single k]
  · simp [Response.ER.poissonMass, poissonWeight]
  · intro b hb
    simp [hb]

/-- The unmarked true star has independent positive and negative Poisson counts. -/
theorem wholeStar_signed_degree_mass (k : Bool → ℕ) :
    (wholeStarLaw {w | w.1.1 = k false ∧ w.2.1 = k true}).toReal =
      poissonWeight Boundary.rate (k false) * poissonWeight Boundary.rate (k true) := by
  change (wholeStarArm.toMeasure.prod wholeStarArm.toMeasure
    ({u | u.1 = k false} ×ˢ {v | v.1 = k true})).toReal = _
  rw [Measure.prod_prod, show wholeStarArm = countedPoisson Boundary.rate wholeChildPrior from rfl,
    countedPoisson_degree_mass _ Boundary.rate_pos.le,
    countedPoisson_degree_mass _ Boundary.rate_pos.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (poisson_nonneg Boundary.rate_pos.le _),
    ENNReal.toReal_ofReal (poisson_nonneg Boundary.rate_pos.le _)]

end PoissonReference

end Response.SATModel.CensusReturn
#print axioms Response.SATModel.CensusReturn.cutoff_signed_profile_gain

#print axioms Response.SATModel.CensusReturn.wholeStar_signed_degree_mass
