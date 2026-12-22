module

public import Palomar.TriangleSampling.Statement
public import CriticalQueryActualLateNativeCriticalSignedComplete
public import CriticalQueryActualLateNativeCriticalNominalSignedComplete
public import JSP960CriticalGrowingWindowEndpoints
public import JSP960SupercriticalQueryContrastEndpoints
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped Classical Topology
open Filter Finset JSP960.RemovalProcess
open JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookSingleSurvival.HistoryExpectation
open JSP960.CodegreeMomentAssembly
open JSP960.CriticalQuery.FixedSample (literalDeletionTerminal native_rank_pathMean_eq_true_greedy
  native_finite_outcome_probability OriginalRank nativeRankSampleLaw
  native_literal_actual_kernel_exact native_literal_reference_kernel_exact
  nativeTunedConditionalTVBad nativeTunedConditionalTV
  native_0795_quenched_critical_tv native_0795_quenched_nominal_critical
  native_0795_uniform_explicit_growing_padded_tv
  native_0795_uniform_explicit_growing_padded_deterministic_mask_tv
  native_actual_37_degree_filter_separation
  native_0795_actual_fixed_supercritical_support_separation
  terminalHostDegreeBad terminal_host_degree_bad_tendsto)
open JSP960.TerminalDegreeAdaptive

namespace Palomar.TriangleSampling
open JSP960.TerminalInvariants JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.HistoryExpectation JSP960.BookPrivateCavity.SameM
open Filter Finset JSP960.CodegreeMomentAssembly
open Model Model.FixedSample Model.Predictable Model.Reference
open scoped Classical Topology

noncomputable section

/-- Probability of a terminal-graph event under successive uniform legal deletions. -/
def terminalProbability (n : ℕ) (A : Model.Graph → Prop) : ℝ :=
  greedyMean (physicalCompleteOffers n) (fun g => bit (@decide (A g) (Classical.propDecidable _)))
    (n.choose 2) (physicalCompleteGraph n)

/-- Compare the full labelled laws for a fixed host, with an admissible sample size
and observed density strictly between zero and one. -/
def fullWithin (n : ℕ) (g : Model.Graph) (k : ℕ) (ε : ℝ) : Prop :=
  let G := physicalSampleHost n g
  let q := nativeLiteralQ n g
  ∃ hn : 0 < n, ∃ hk : k ≤ (univ : Finset (Fin n)).card, ∃ hq : 0 < q, ∃ h1 : q < 1,
    EventTVBound (nativeHostHoleLabelledLaw G univ k hk ⟨0, hn⟩).mass
      (nativeERResidualLabelledLaw k q hq h1).mass ε

/-- Query only the specified pairs. The reference conditions on exactly the
triangles with all three pairs in the mask. -/
def maskWithin (n : ℕ) (g : Model.Graph) (k : ℕ) (M : Finset (Finset (Fin k))) (ε : ℝ) : Prop :=
  let G := physicalSampleHost n g
  let q := nativeLiteralQ n g
  ∃ hn : 0 < n, ∃ hk : k ≤ (univ : Finset (Fin n)).card, ∃ hq : 0 < q, ∃ h1 : q < 1,
    ∃ hM : 0 < eventProb (bitField (E := ↥M) q hq.le h1.le) (nativeVisibleMaskGood univ M),
    EventTVBound
      (mapLaw (nativeHostHoleLabelledLaw G univ k hk ⟨0, hn⟩) (nativeAdjacencyMaskProjection M)).mass
      (nativeVetoNormalizedLaw (bitField (E := ↥M) q hq.le h1.le)
        (nativeVisibleMaskGood univ M) hM).mass ε

/-- The same-density triangle-free reference has TV at least one minus ε. -/
def separated (n : ℕ) (g : Model.Graph) (c ε : ℝ) : Prop :=
  let G := physicalSampleHost n g
  let q := nativeLiteralQ n g
  let k := ⌊c / q⌋₊
  ∃ hn : 0 < n, ∃ hk : k ≤ (univ : Finset (Fin n)).card, ∃ hq : 0 < q, ∃ h1 : q < 1,
    1 - ε ≤ halfMassL1 (nativeHostHoleLabelledLaw G univ k hk ⟨0, hn⟩)
      (nativeERResidualLabelledLaw k q hq h1)

/-- Probability of a labelled canvas event after choosing a terminal host. -/
def canvasProbability (n : ℕ) (K : Model.Graph →FiniteLaw (NativeQueryCanvas n))
    (E : NativeQueryCanvas n→Prop) : ℝ :=
  greedyMean (physicalCompleteOffers n) (fun g=>eventProb (K g) E) (n.choose 2) (physicalCompleteGraph n)

/-- Use the same normalized mass table in the original finite-law type. -/
private def liftLaw {X : Type*} [Fintype X] (P : Model.FiniteLaw X) :
    JSP960.CriticalQuery.FiniteLaw X :=
  ⟨P.mass, P.nonneg, P.total⟩

private theorem lift_tuned_actual (n : ℕ) (g : Model.Graph) (t : ℝ) :
    liftLaw (nativeLiteralTunedActual n g t) =
      JSP960.CriticalQuery.FixedSample.nativeLiteralTunedActual n g t := by
  have valid : nativeLiteralTunedValidity n g t ↔
      JSP960.CriticalQuery.FixedSample.nativeLiteralTunedValidity n g t := Iff.rfl
  by_cases h : nativeLiteralTunedValidity n g t
  · simp only [nativeLiteralTunedActual, JSP960.CriticalQuery.FixedSample.nativeLiteralTunedActual,
      dite_eq_left h, dite_eq_left (valid.mp h)]
    rfl
  · simp only [nativeLiteralTunedActual, JSP960.CriticalQuery.FixedSample.nativeLiteralTunedActual,
      dite_eq_right h, dite_eq_right (fun hv => h (valid.mpr hv))]
    rfl

private theorem lift_tuned_reference (n : ℕ) (g : Model.Graph) (t : ℝ) :
    liftLaw (nativeLiteralTunedReference n g t) =
      JSP960.CriticalQuery.FixedSample.nativeLiteralTunedReference n g t := by
  have valid : nativeLiteralTunedValidity n g t ↔
      JSP960.CriticalQuery.FixedSample.nativeLiteralTunedValidity n g t := Iff.rfl
  by_cases h : nativeLiteralTunedValidity n g t
  · simp only [nativeLiteralTunedReference,
      JSP960.CriticalQuery.FixedSample.nativeLiteralTunedReference, dite_eq_left h, dite_eq_left (valid.mp h)]
    rfl
  · simp only [nativeLiteralTunedReference,
      JSP960.CriticalQuery.FixedSample.nativeLiteralTunedReference,
      dite_eq_right h, dite_eq_right (fun hv => h (valid.mpr hv))]
    rfl

private theorem lift_fixed_actual (n : ℕ) (g : Model.Graph) (k : ℕ) :
    liftLaw (nativeLiteralFixedSizeActual n g k) =
      JSP960.CriticalQuery.FixedSample.nativeLiteralFixedSizeActual n g k := by
  by_cases h : 0 < n ∧ k ≤ n
  · simp only [nativeLiteralFixedSizeActual,
      JSP960.CriticalQuery.FixedSample.nativeLiteralFixedSizeActual, dite_eq_left h]
    rfl
  · simp only [nativeLiteralFixedSizeActual,
      JSP960.CriticalQuery.FixedSample.nativeLiteralFixedSizeActual, dite_eq_right h]
    rfl

private theorem lift_fixed_reference (n : ℕ) (g : Model.Graph) (k : ℕ) :
    liftLaw (nativeLiteralFixedSizeReference n g k) =
      JSP960.CriticalQuery.FixedSample.nativeLiteralFixedSizeReference n g k := by
  have valid : (k ≤ n ∧ 0 < nativeLiteralQ n g ∧ nativeLiteralQ n g < 1) ↔
      (k ≤ n ∧ 0 < JSP960.CriticalQuery.FixedSample.nativeLiteralQ n g ∧
        JSP960.CriticalQuery.FixedSample.nativeLiteralQ n g < 1) := Iff.rfl
  by_cases h : k ≤ n ∧ 0 < nativeLiteralQ n g ∧ nativeLiteralQ n g < 1
  · simp only [nativeLiteralFixedSizeReference,
      JSP960.CriticalQuery.FixedSample.nativeLiteralFixedSizeReference,
      dite_eq_left h, dite_eq_left (valid.mp h)]
    rfl
  · simp only [nativeLiteralFixedSizeReference,
      JSP960.CriticalQuery.FixedSample.nativeLiteralFixedSizeReference,
      dite_eq_right h, dite_eq_right (fun hv => h (valid.mpr hv))]
    rfl

private theorem halfMassL1_eq {X : Type*} [Fintype X] (P Q : Model.FiniteLaw X) :
    halfMassL1 P Q = JSP960.CriticalQuery.Predictable.halfMassL1 (liftLaw P) (liftLaw Q) := rfl

private theorem canvasProbability_eq (n : ℕ)
    (K : Model.Graph → Model.FiniteLaw (NativeQueryCanvas n))
    (E : NativeQueryCanvas n → Prop) :
    canvasProbability n K E =
      JSP960.CriticalQuery.FixedSample.nativeLiteralCanvasProbability n (fun g => liftLaw (K g)) E := rfl

/-- Over the terminal law, all labelled sample event probabilities approach the
triangle-free reference at the size centered by the realized density. -/
theorem annealed_tuned (t : ℝ) :
    ∀ ε>0,∀ᶠ n : ℕ in atTop,∀ E : NativeQueryCanvas n→Prop,
      |canvasProbability n (fun g=>nativeLiteralTunedActual n g t) E -
       canvasProbability n (fun g=>nativeLiteralTunedReference n g t) E|≤ε := by
  simpa only [canvasProbability_eq, lift_tuned_actual, lift_tuned_reference] using
    JSP960.CriticalQuery.FixedSample.native_0795_uniform_deletion_critical t

/-- The analogous annealed comparison at the deterministic critical size. -/
theorem annealed_nominal (t : ℝ) :
    ∀ ε>0,∀ᶠ n : ℕ in atTop,∀ E : NativeQueryCanvas n→Prop,
      |canvasProbability n
        (fun g=>nativeLiteralFixedSizeActual n g (nativeNominalCriticalSize n t)) E -
       canvasProbability n
        (fun g=>nativeLiteralFixedSizeReference n g (nativeNominalCriticalSize n t)) E|≤ε := by
  simpa only [canvasProbability_eq, lift_fixed_actual, lift_fixed_reference] using!
    JSP960.CriticalQuery.FixedSample.native_0795_uniform_deletion_nominal_critical t

/-- Uniformly for every size up to the growing cap and every labelled sample
event, the two annealed probabilities have vanishing difference. -/
theorem annealed_growing (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ k≤nativeGrowingNominalSampleCap n,∀ E : NativeQueryCanvas n→Prop,
      |canvasProbability n (fun g=>nativeLiteralFixedSizeActual n g k) E -
       canvasProbability n (fun g=>nativeLiteralFixedSizeReference n g k) E|≤ε := by
  simpa only [canvasProbability_eq, lift_fixed_actual, lift_fixed_reference] using!
    JSP960.CriticalQuery.FixedSample.native_0795_uniform_deletion_explicit_growing_padded ε hε

private theorem literal_probability_as_priority (n : ℕ) (A : Model.Graph → Prop) :
    terminalProbability n A =
      prob (nativeRankSampleLaw n) (fun z => t4ClassicalBit (A (literalDeletionTerminal n z))) :=
  (native_rank_pathMean_eq_true_greedy n (fun g => bit (t4ClassicalBit (A g)))).symm.trans
    (native_finite_outcome_probability _ _)

private theorem vanishing_of_priority_bound (good : (n : ℕ) → Model.Graph → Prop)
    (bad : (n : ℕ) → OriginalRank n → Bool)
    (hb : Tendsto (fun n => prob (nativeRankSampleLaw n) (bad n)) atTop (𝓝 0))
    (h : ∀ᶠ n : ℕ in atTop, ∀ z : OriginalRank n,
      bad n z = false → good n (literalDeletionTerminal n z)) :
    Tendsto (fun n => terminalProbability n (fun g => ¬ good n g)) atTop (𝓝 0) := by
  simp only [literal_probability_as_priority]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    unfold prob
    apply sum_nonneg
    intro z hz
    apply mul_nonneg ((nativeRankSampleLaw n).weight_nonneg z hz)
    unfold bit
    split <;> norm_num
  · filter_upwards [h] with n hn
    refine JSP960.BookJointSurvival.prob_mono_on _ _ _ (fun z _ hz => ?_)
    by_contra hbad
    exact (t4ClassicalBit_iff _).mp hz (hn z (Bool.eq_false_of_not_eq_true hbad))

/-- At the size centered by the realized density, the conditional TV
between the two labelled canvas laws converges to zero in probability. -/
theorem tuned_quenched (t ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => terminalProbability n (fun g => ε <
      halfMassL1 (nativeLiteralTunedActual n g t) (nativeLiteralTunedReference n g t)))
      atTop (𝓝 0) := by
  simpa only [literal_probability_as_priority, halfMassL1_eq, lift_tuned_actual, lift_tuned_reference,
    native_literal_actual_kernel_exact,
    native_literal_reference_kernel_exact, nativeTunedConditionalTVBad, nativeTunedConditionalTV,
    t4ClassicalBit] using! native_0795_quenched_critical_tv t ε hε

/-- At the deterministic critical size, the conditional TV tends to zero
in probability over the terminal host. The reference density is still observed. -/
theorem nominal_quenched (t ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => terminalProbability n
      (fun g => ¬ fullWithin n g (nativeNominalCriticalSize n t) ε)) atTop (𝓝 0) := by
  obtain ⟨bad, hb, h⟩ := native_0795_quenched_nominal_critical t ε hε
  refine vanishing_of_priority_bound _ bad hb ?_
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with n hn hnPos
  intro z hz
  obtain ⟨hk, hq, h1, hTV⟩ := hn z hz ⟨0, hnPos⟩
  exact ⟨hnPos, hk, hq, h1, hTV⟩

/-- One event of vanishing host probability controls all sizes at most the
growing nominal cap, including every smaller integer sample size. -/
theorem growing_quenched (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => terminalProbability n
      (fun g => ¬ ∀ k ≤ nativeGrowingNominalSampleCap n, fullWithin n g k ε))
      atTop (𝓝 0) := by
  obtain ⟨bad, hb, h⟩ := native_0795_uniform_explicit_growing_padded_tv ε hε
  refine vanishing_of_priority_bound _ bad hb ?_
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with n hn hnPos
  intro z hz k hK
  obtain ⟨hk, hq, h1, hTV⟩ := hn z hz ⟨0, hnPos⟩ k hK
  exact ⟨hnPos, hk, hq, h1, hTV⟩

/-- In the same growing range, one event of vanishing host probability
controls every predetermined mask of unordered sample pairs. -/
theorem growing_masks_quenched (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => terminalProbability n (fun g => ¬
      ∀ k ≤ nativeGrowingNominalSampleCap n, ∀ M : Finset (Finset (Fin k)),
        M ⊆ (univ : Finset (Fin k)).powersetCard 2 → maskWithin n g k M ε))
      atTop (𝓝 0) := by
  obtain ⟨bad, hb, h⟩ := native_0795_uniform_explicit_growing_padded_deterministic_mask_tv ε hε
  refine vanishing_of_priority_bound _ bad hb ?_
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with n hn hnPos
  intro z hz k hK M hM
  obtain ⟨hk, hq, h1, hMPos, hTV⟩ := hn z hz ⟨0, hnPos⟩ k hK M hM
  exact ⟨hnPos, hk, hq, h1, hMPos, hTV⟩

/-- For a realized-density multiplier of 3.7, the conditional TV tends to one. -/
theorem supercritical_37 (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => terminalProbability n (fun g => ¬ separated n g (37/10) ε))
      atTop (𝓝 0) := by
  refine vanishing_of_priority_bound _ terminalHostDegreeBad terminal_host_degree_bad_tendsto ?_
  filter_upwards [native_actual_37_degree_filter_separation ε hε,
    eventually_ge_atTop (1 : ℕ)] with n hn hnPos
  intro z hz
  obtain ⟨hk, hq, h1, hTV⟩ := hn z hz ⟨0, hnPos⟩
  exact ⟨hnPos, hk, hq, h1, hTV⟩

/-- The same conditional separation holds for every fixed multiplier above four. -/
theorem supercritical_above_four (c ε : ℝ) (hc : 4 < c) (hε : 0 < ε) :
    Tendsto (fun n => terminalProbability n (fun g => ¬ separated n g c ε))
      atTop (𝓝 0) := by
  refine vanishing_of_priority_bound _ terminalHostDegreeBad terminal_host_degree_bad_tendsto ?_
  filter_upwards [native_0795_actual_fixed_supercritical_support_separation c ε hc hε,
    eventually_ge_atTop (1 : ℕ)] with n hn hnPos
  intro z hz
  obtain ⟨hk, hq, h1, hTV⟩ := hn z hz ⟨0, hnPos⟩
  exact ⟨hnPos, hk, hq, h1, hTV⟩

end
end Palomar.TriangleSampling
