module

public import SATEnergyOrdinaryJoinSignedWords
public import SATEnergyOrdinarySignedTailBill
public import SATEnergyActualDegreeTail
@[expose] public section

/-! Apply the finite signed-census bill to the degree cutoff of a true marked
star. The cutoff tail tends to zero and is priced only at the singleton cells.
The final finite rounded histogram is explicit, not packaged as an ambient axiom. -/

noncomputable section
open scoped Classical BigOperators ENNReal Topology
open MeasureTheory Set Finset Filter
namespace Response.SATModel.CensusReturn

open EnergyBridge

variable {Y T : Type} [MeasurableSpace Y] [Nonempty Y]
variable {F : WholeStar → CountedReport Y × CountedReport Y}

def signedPoissonReference (k : Bool → ℕ) : ℝ :=
  poissonWeight Boundary.rate (k false) * poissonWeight Boundary.rate (k true)

theorem signedPoissonReference_pos (k : Bool → ℕ) : 0 < signedPoissonReference k := by
  change 0 < poissonWeight Boundary.rate (k false) * poissonWeight Boundary.rate (k true)
  unfold poissonWeight
  exact mul_pos (div_pos (mul_pos (Real.exp_pos _) (pow_pos Boundary.rate_pos _)) (by positivity))
    (div_pos (mul_pos (Real.exp_pos _) (pow_pos Boundary.rate_pos _)) (by positivity))

theorem signedPoissonReference_singleton (b : Bool) :
    signedPoissonReference (singletonSign b) = signedPoissonReference (singletonSign false) := by
  cases b
  · rfl
  · simp [signedPoissonReference, singletonSign, mul_comm]

theorem marked_wholeStar_degree_integral_finite
    (hF : Measurable F) (hL : ∀ p, (F p).1.1 = p.1.1)
    (hR : ∀ p, (F p).2.1 = p.2.1) :
    (∫⁻ w : CountedReport (Bool × Y), (w.1 : ℝ≥0∞) ∂wholeStarMarkedLaw F) ≠ ∞ := by
  have hM : Measurable (fun w : CountedReport (Bool × Y) => (w.1 : ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
      (measurable_of_sigma_components (fun _ => measurable_const))
  unfold wholeStarMarkedLaw
  have hJ : Measurable (fun w : WholeStar => joinSignedWords (F w).1 (F w).2) :=
    joinSignedWords_measurable.comp hF
  rw [lintegral_map hM hJ]
  have hle : (∫⁻ w : WholeStar, ((joinSignedWords (F w).1 (F w).2).1 : ℝ≥0∞) ∂wholeStarLaw) ≤
      ∫⁻ w, (bareStarDegree w : ℝ≥0∞)^2 ∂wholeStarLaw := by
    apply lintegral_mono
    intro w
    have hl : (joinSignedWords (F w).1 (F w).2).1 = bareStarDegree w := by
      simp only [joinSignedWords, hL, hR, bareStarDegree]
    change ((joinSignedWords (F w).1 (F w).2).1 : ℝ≥0∞) ≤ (bareStarDegree w : ℝ≥0∞)^2
    rw [hl]
    exact_mod_cast Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) (bareStarDegree w)
  exact ne_top_of_le_ne_top bareStar_degree_sq_finite hle

theorem marked_wholeStar_cutoff_tail_finite [Countable Y] [MeasurableSingletonClass Y]
    (hF : Measurable F) (hL : ∀ p, (F p).1.1 = p.1.1)
    (hR : ∀ p, (F p).2.1 = p.2.1) (D : ℕ) :
    largeWordSocketBudget (wholeStarMarkedLaw F) D ≠ ∞ := by
  apply ne_top_of_le_ne_top (marked_wholeStar_degree_integral_finite hF hL hR)
  unfold largeWordSocketBudget
  calc
    _ ≤ ∫⁻ w : CountedReport (Bool × Y) in Set.univ, (w.1 : ℝ≥0∞) ∂wholeStarMarkedLaw F :=
      lintegral_mono_set (Set.subset_univ _)
    _ = _ := by rw [Measure.restrict_univ]

theorem marked_wholeStar_cutoff_tail_toZero [Countable Y] [MeasurableSingletonClass Y]
    (hF : Measurable F) (hL : ∀ p, (F p).1.1 = p.1.1)
    (hR : ∀ p, (F p).2.1 = p.2.1) :
    Tendsto (fun D => (largeWordSocketBudget (wholeStarMarkedLaw F) D).toReal) atTop (𝓝 0) := by
  have h := largeWordSocketBudget_tendsto (wholeStarMarkedLaw F)
    (marked_wholeStar_degree_integral_finite hF hL hR)
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

theorem actual_cutoff_histogram_cost [Countable Y] [MeasurableSingletonClass Y] [Fintype T]
    (hF : Measurable F) (hL : ∀ p, (F p).1.1 = p.1.1)
    (hR : ∀ p, (F p).2.1 = p.2.1)
    (D : ℕ) (τ : Measure (CountedReport (Bool × Y)))
    (hτ : τ ≤ splitLargeWordLaw (wholeStarMarkedLaw F) D)
    (e : T ↪ (Bool → ℕ)) (k : T → ℕ) (err : T → ℝ) {n : ℕ}
    (hk : ∑ a, k a = n) (hn : 0 < n) (he : ∀ a, 0 ≤ err a)
    (hr : ∀ a, (k a : ℝ) / n ≤ (τ {w | signedProfile Prod.fst w = e a}).toReal + err a) :
    censusCost k (signedPoissonReference ∘ e) ≤ (n : ℝ) *
      (2 * ((largeWordSocketBudget (wholeStarMarkedLaw F) D).toReal /
          signedPoissonReference (singletonSign false)) +
        ∑ a, err a / signedPoissonReference (e a)) := by
  let : IsProbabilityMeasure (wholeStarMarkedLaw F) := by
    unfold wholeStarMarkedLaw
    exact (Measure.isProbabilityMeasure_map_iff (joinSignedWords_measurable.comp hF).aemeasurable).2
      inferInstance
  refine censusCost_le_signed_singleton_tail e k (signedPoissonReference ∘ e) err hk hn
    (fun a => signedPoissonReference_pos (e a)) he ENNReal.toReal_nonneg
    (signedPoissonReference_pos _) (fun a b h => ?_) (fun a => ?_)
  · change signedPoissonReference (e a) = signedPoissonReference (singletonSign false)
    rw [h, signedPoissonReference_singleton]
  · have hh := cutoff_signed_profile_gain_toReal Prod.fst (wholeStarMarkedLaw F) τ D hτ
      (e a) (marked_wholeStar_cutoff_tail_finite hF hL hR D)
    rw [marked_wholeStar_signed_reference hF hL hR] at hh
    exact (hr a).trans (add_le_add_left hh (err a))


section RootedMarkedInput

variable {Q : Type} [MeasurableSpace Q] {μ : Measure Q}
variable {p : Q → WholeStar} {G : Q → CountedReport Y × CountedReport Y}

def rootedSignedWordLaw (μ : Measure Q) (G : Q → CountedReport Y × CountedReport Y) :
    Measure (CountedReport (Bool × Y)) :=
  Measure.map (fun w => joinSignedWords (G w).1 (G w).2) μ

theorem rooted_signed_degree_integral_finite (hp : Measurable p)
    (hbare : Measure.map p μ = wholeStarLaw)
    (hG : Measurable G) (hL : ∀ z, (G z).1.1 = (p z).1.1)
    (hR : ∀ z, (G z).2.1 = (p z).2.1) :
    (∫⁻ w : CountedReport (Bool × Y), (w.1 : ℝ≥0∞) ∂rootedSignedWordLaw μ G) ≠ ∞ := by
  have hM : Measurable (fun w : CountedReport (Bool × Y) => (w.1 : ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
      (measurable_of_sigma_components (fun _ => measurable_const))
  have hD : Measurable (fun w : WholeStar => (bareStarDegree w : ℝ≥0∞)) := by
    have hN : Measurable (fun w : CountedReport WholeClauseHalf => (w.1 : ℝ≥0∞)) :=
      (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp countedDegreeNat_measurable
    have hpq : Measurable (fun w : WholeStar => ((w.1.1 : ℝ≥0∞) + (w.2.1 : ℝ≥0∞))) :=
      (hN.comp measurable_fst).add (hN.comp measurable_snd)
    simpa only [bareStarDegree, Nat.cast_add] using hpq
  have hJ : Measurable (fun w : Q => joinSignedWords (G w).1 (G w).2) :=
    joinSignedWords_measurable.comp hG
  unfold rootedSignedWordLaw
  rw [lintegral_map hM hJ]
  have hEq (z : Q) : (joinSignedWords (G z).1 (G z).2).1 = bareStarDegree (p z) := by
    simp only [joinSignedWords, hL, hR, bareStarDegree]
  simp_rw [hEq]
  rw [← lintegral_map hD hp, hbare]
  apply ne_top_of_le_ne_top bareStar_degree_sq_finite
  apply lintegral_mono
  intro w
  change (bareStarDegree w : ℝ≥0∞) ≤ (bareStarDegree w : ℝ≥0∞)^2
  exact_mod_cast Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) (bareStarDegree w)

theorem rooted_signed_cutoff_tail_finite [Countable Y] [MeasurableSingletonClass Y]
    (hp : Measurable p) (hbare : Measure.map p μ = wholeStarLaw) (hG : Measurable G)
    (hL : ∀ z, (G z).1.1 = (p z).1.1) (hR : ∀ z, (G z).2.1 = (p z).2.1) (D : ℕ) :
    largeWordSocketBudget (rootedSignedWordLaw μ G) D ≠ ∞ := by
  apply ne_top_of_le_ne_top (rooted_signed_degree_integral_finite hp hbare hG hL hR)
  unfold largeWordSocketBudget
  calc
    _ ≤ ∫⁻ w : CountedReport (Bool × Y) in Set.univ, (w.1 : ℝ≥0∞) ∂rootedSignedWordLaw μ G :=
      lintegral_mono_set (Set.subset_univ _)
    _ = _ := by rw [Measure.restrict_univ]

theorem rooted_signed_cutoff_tail_toZero [Countable Y] [MeasurableSingletonClass Y]
    (hp : Measurable p) (hbare : Measure.map p μ = wholeStarLaw) (hG : Measurable G)
    (hL : ∀ z, (G z).1.1 = (p z).1.1) (hR : ∀ z, (G z).2.1 = (p z).2.1) :
    Tendsto (fun D => (largeWordSocketBudget (rootedSignedWordLaw μ G) D).toReal) atTop (𝓝 0) := by
  have h := largeWordSocketBudget_tendsto (rootedSignedWordLaw μ G)
    (rooted_signed_degree_integral_finite hp hbare hG hL hR)
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

theorem actual_rooted_cutoff_histogram_cost [Countable Y] [MeasurableSingletonClass Y] [Fintype T]
    (hp : Measurable p) (hbare : Measure.map p μ = wholeStarLaw) (hG : Measurable G)
    (hL : ∀ z, (G z).1.1 = (p z).1.1) (hR : ∀ z, (G z).2.1 = (p z).2.1)
    (D : ℕ) (τ : Measure (CountedReport (Bool × Y)))
    (hτ : τ ≤ splitLargeWordLaw (rootedSignedWordLaw μ G) D)
    (e : T ↪ (Bool → ℕ)) (k : T → ℕ) (err : T → ℝ) {n : ℕ}
    (hk : ∑ a, k a = n) (hn : 0 < n) (he : ∀ a, 0 ≤ err a)
    (hr : ∀ a, (k a : ℝ) / n ≤ (τ {w | signedProfile Prod.fst w = e a}).toReal + err a) :
    censusCost k (signedPoissonReference ∘ e) ≤ (n : ℝ) *
      (2 * ((largeWordSocketBudget (rootedSignedWordLaw μ G) D).toReal /
          signedPoissonReference (singletonSign false)) +
        ∑ a, err a / signedPoissonReference (e a)) := by
  let : IsProbabilityMeasure μ := by
    apply (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).1
    rw [hbare]
    infer_instance
  let : IsProbabilityMeasure (rootedSignedWordLaw μ G) := by
    unfold rootedSignedWordLaw
    exact (Measure.isProbabilityMeasure_map_iff (joinSignedWords_measurable.comp hG).aemeasurable).2
      inferInstance
  refine censusCost_le_signed_singleton_tail e k (signedPoissonReference ∘ e) err hk hn
    (fun a => signedPoissonReference_pos (e a)) he ENNReal.toReal_nonneg
    (signedPoissonReference_pos _) (fun a b h => ?_) (fun a => ?_)
  · change signedPoissonReference (e a) = signedPoissonReference (singletonSign false)
    rw [h, signedPoissonReference_singleton]
  · have hh := cutoff_signed_profile_gain_toReal Prod.fst (rootedSignedWordLaw μ G) τ D hτ
      (e a) (rooted_signed_cutoff_tail_finite hp hbare hG hL hR D)
    have hRef : (rootedSignedWordLaw μ G {w | signedProfile Prod.fst w = e a}).toReal =
        signedPoissonReference (e a) :=
      rooted_marked_wholeStar_signed_reference μ hp hbare hG hL hR (e a)
    rw [hRef] at hh
    exact (hr a).trans (add_le_add_left hh (err a))

end RootedMarkedInput
end Response.SATModel.CensusReturn

#print axioms Response.SATModel.CensusReturn.marked_wholeStar_cutoff_tail_toZero
#print axioms Response.SATModel.CensusReturn.actual_cutoff_histogram_cost

#print axioms Response.SATModel.CensusReturn.rooted_signed_cutoff_tail_toZero
#print axioms Response.SATModel.CensusReturn.actual_rooted_cutoff_histogram_cost
