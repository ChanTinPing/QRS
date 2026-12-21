module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostStrongPrefixGuard
public import TerminalDegreeLateEnergyThinActualGuard
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.GlobalRankLaw JSP960.BookSingleSurvival.IntegerCut
open JSP960.CodegreeMomentAssembly
open scoped Classical Topology BigOperators
noncomputable section

theorem degree_gate_tracking_hit_horizon_mono (T : Finset Offer) (F : Finset Edge)
    (S P : TrackingState→Prop) (i j : ℕ) (h : i≤j) (z : TrackingState) :
    trackingHit T F S P i z≤trackingHit T F S P j z := by
  classical
  induction i generalizing j z with
  | zero =>
    rw [trackingHit_zero]
    by_cases hp : P z
    · cases j with
      | zero => rw [trackingHit_zero]
      | succ j => rw [trackingHit_now T F S P (j+1) z hp]; simp [trackingBit,hp]
    · simpa [trackingBit,hp] using trackingHit_nonneg T F S P j z
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      by_cases hp : P z
      · rw [trackingHit_now T F S P (i+1) z hp,trackingHit_now T F S P (j+1) z hp]
      by_cases hS : S z ∨ ¬(ordinaryChoices T z.graph F).Nonempty
      · rw [trackingHit_stop T F S P (i+1) z hp hS,trackingHit_stop T F S P (j+1) z hp hS]
      have hs : ¬S z := fun h=>hS (Or.inl h)
      have hNe : (ordinaryChoices T z.graph F).Nonempty := by tauto
      rw [trackingHit_go T F S P i z hp hs hNe,trackingHit_go T F S P j z hp hs hNe]
      exact div_le_div_of_nonneg_right
        (sum_le_sum (fun t _=>ih j (Nat.le_of_succ_le_succ h) _)) (Nat.cast_nonneg _)

theorem degree_gate_actualCut_antitone_exponent (N : ℕ) (hn : 1≤N) {a b : ℝ} (hab : a≤b) :
    JSP960.BookSingleSurvival.IntegerCut.actualCut b N ≤ JSP960.BookSingleSurvival.IntegerCut.actualCut a N := by
  have hN : (1:ℝ)≤N := by exact_mod_cast hn
  have hP : polynomialTarget a N≤polynomialTarget b N :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  unfold JSP960.BookSingleSurvival.IntegerCut.actualCut chosenCut
  apply Nat.floor_mono
  have hm : (0:ℝ)≤N.choose 2 := by positivity
  nlinarith only [mul_nonneg (sub_nonneg.mpr hP) hm]

theorem late_degree_thin_early_triple_horizon (N : ℕ) (hN : 12≤N) :
    JSP960.BookSingleSurvival.IntegerCut.actualCut (1/7:ℝ) N≤JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta N := by
  exact degree_gate_actualCut_antitone_exponent N (by omega)
    (by norm_num [lateDegreeThinEta])

/-- Obtain an unconditional triple-host tail at the earlier density cut by
charging the old (independently verified) guard only before that cut. -/
theorem degree_gate_early_triple_unconditional (q : ℝ) (hq : 0≤q) :
    ∃ r : ℕ,∀ᶠ N : ℕ in atTop,
      let h := JSP960.BookSingleSurvival.IntegerCut.actualCut (1/7) N
      trackingHit (physicalCompleteOffers N) ∅ (fun _=>False)
        (fun z=>z.index=h ∧ degreeGateTripleLarge N r z.graph)
        h (physicalCompleteTrackingState N)≤6*(N:ℝ)^(-q) := by
  let a := canonicalBFLError
  let c := a/12
  have ha : 0<a := by norm_num [a,canonicalBFLError,canonicalBFLGamma,canonicalBFLM]
  have hc : 0<c := by positivity
  have hca : 6*c≤a := by dsimp [c]; linarith
  have hcw : 6*c≤2*sharedCutEta := by norm_num [c,a,canonicalBFLError,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have hcm : 6*c≤1/2 := by norm_num [c,a,canonicalBFLError,canonicalBFLGamma,canonicalBFLM]
  have haγ : a<canonicalBFLGamma := by norm_num [a,canonicalBFLError,canonicalBFLGamma,canonicalBFLM]
  obtain ⟨r,hr⟩ := degree_gate_actual_triple_cut_event hc hca hcw hcm q
  refine ⟨r,?_⟩
  filter_upwards [hr,t4_eventually_cut_gate ha haγ q hq,eventually_ge_atTop (12:ℕ)] with N htr hbad hN
  intro h
  let T := physicalCompleteOffers N
  let s := physicalCompleteTrackingState N
  let good := t4ActualGood N a
  let H := lowerCommonSteps N
  let B (z : TrackingState) := ¬good z.index z.graph
  let P (z : TrackingState) := z.index=h ∧ degreeGateTripleLarge N r z.graph
  let Q (z : TrackingState) := z.index=h ∧ good z.index z.graph ∧ degreeGateTripleLarge N r z.graph
  have hB : trackingHit T ∅ (fun _=>False) B H s≤5*(N:ℝ)^(-q) := by
    rw [←prefix_bad_trace_eq_tracking_no_exhaustion T (CompleteAcceptedAt N) good
      (fun _ _ t hs ht=>hs.step (mem_filter.mp ht).2)
      (fun i G _ hg=>degree_gate_t4_good_nonempty N hN a ha i G hg)
      H s (physicalCompleteStateOK_start N)]
    change prob (prefixLaw T H (physicalCompleteGraph N)) _≤_
    rw [←rank_accepted_prefix_probability T H (physicalCompleteGraph N) (completeInitial_nodup N)]
    exact hbad
  have hEarly : h≤H := degree_gate_early_cut_le_shared N hN
  have hBM := (degree_gate_tracking_hit_horizon_mono T ∅ (fun _=>False) B h H hEarly s).trans hB
  have hI : ∀ z,P z→Q z∨B z := by
    intro z hz
    by_cases hh : good z.index z.graph
    · exact Or.inl ⟨hz.1,hh,hz.2⟩
    · exact Or.inr hh
  have hA := trackingHit_or_split_new_guard T ∅ (fun _=>False) Q B h s
  simp only [false_or] at hA
  have hTot := (trackingHit_mono T ∅ (fun _=>False) P (fun z=>Q z∨B z) hI h s).trans
    (hA.trans (add_le_add htr hBM))
  linarith only [hTot]

#print axioms degree_gate_early_triple_unconditional
#print axioms degree_gate_tracking_hit_horizon_mono
#print axioms late_degree_thin_early_triple_horizon
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
