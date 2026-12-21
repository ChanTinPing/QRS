module

public import TrueFourCycleEffectiveShortOccupiedNativeMean
public import TrueFourCycleEffectiveShortOccupiedPathCount
public import TrueFourCycleEffectiveShortOccupiedNativeNumeric
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset Filter
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookSingleSurvival.SpreadFromGuard
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators Topology
noncomputable section

def effectivePhysicalClosedPathScore (N r : ℕ) (D : ℝ) (G : Graph) : ℝ :=
  if ∀ e∈G.toFinset,e.1<e.2 ∧ e.2<N then Fintype.card (effectivePhysicalClosedPath G r D) else 0

theorem effective_short_physical_paths_native_prefix_mean (N r : ℕ) (hN : 12≤N) (a D : ℝ) :
    let H := lowerCommonSteps N
    let m₀ := lowerCommonM₀ N
    let Y := (N:ℝ)^(2*sharedCutEta)
    let δ := (N:ℝ)^(-a)
    let cap := 2*(r+3)
    let S := uniformSpreadMultiplier cap H Y δ m₀
    spreadLoss cap Y δ≤1 →
    guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
      (effectivePhysicalClosedPathScore N r D) H 0 (physicalCompleteGraph N)≤
      S*N*(lowerCommonD N)^(r+3) := by
  intro H m₀ Y δ cap S hLoss
  refine (guardedHostMean_mono _ _ _ _ (fun G=>?_) H 0 (physicalCompleteGraph N)).trans
    (effective_short_wheels_native_prefix_mean N r hN a hLoss)
  unfold effectivePhysicalClosedPathScore
  split
  · rename_i hg
    exact effective_physical_closed_path_count_le_closed_wheels N r G D
      (fun e he=>(hg e he).1) (fun e he=>(hg e he).2)
  · unfold effectiveCountOccupiedWheels hostSeedIndicator
    exact Finset.sum_nonneg fun _ _=>by split <;> norm_num

#print axioms effective_short_physical_paths_native_prefix_mean

theorem effective_short_physical_paths_prefix_mean_eventually (r : ℕ) {a : ℝ} (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, ∀ D : ℝ,
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (effectivePhysicalClosedPathScore N r D) (lowerCommonSteps N) 0 (physicalCompleteGraph N)  ≤ 
          2*(N:ℝ)*(lowerCommonD N)^(r+3) := by
  have he₀ : 0 ≤ sharedCutEta := by norm_num [sharedCutEta]
  have he₁ : sharedCutEta ≤ 1/2 := by norm_num [sharedCutEta]
  have heP : (0:ℝ)<2*sharedCutEta := by norm_num [sharedCutEta]
  have hPar := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (effective_short_prefix_spread_numeric (2*(r+3)) ha heP)
  filter_upwards [hPar,eventually_ge_atTop (12:ℕ)] with N hNum hN D
  let H := lowerCommonSteps N
  let m₀ := lowerCommonM₀ N
  let m := m₀-3*(H:ℝ)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hCorr := wheel_integerCut_corridor hN he₀ he₁ H le_rfl
  rw [←wheel_completeMass_choose,←lowerCommonM₀_matches_completeMass] at hCorr
  have hm : (N:ℝ)/4 ≤ m := by
    have h : (N:ℝ)^(1:ℝ) ≤ (N:ℝ)^(3/2+sharedCutEta) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    rw [Real.rpow_one] at h
    exact (div_le_div_of_nonneg_right h (by norm_num)).trans hCorr.1
  have hm₀ : m₀ ≤ (N:ℝ)^2 := by
    unfold m₀
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    exact_mod_cast Nat.choose_le_pow N 2
  obtain ⟨hLoss,hS⟩ := hNum m₀ m hm hCorr.2.1 hm₀
  refine (effective_short_physical_paths_native_prefix_mean N r hN a D hLoss).trans ?_
  have hD : 0 ≤ lowerCommonD N := by
    rw [lowerCommonD_matches_wheelDensity,←lowerCommonM₀_matches_completeMass]
    unfold wheelCutDensity
    positivity
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg N)) (pow_nonneg hD _)

theorem effective_short_physical_paths_prefix_tail_eventually (r : ℕ) {a : ℝ} (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, ∀ D L : ℝ,0 < L →
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (fun g=>if L*(N:ℝ)*(lowerCommonD N)^(r+3) ≤ effectivePhysicalClosedPathScore N r D g then 1 else 0)
        (lowerCommonSteps N) 0 (physicalCompleteGraph N) ≤ 2/L := by
  filter_upwards [effective_short_physical_paths_prefix_mean_eventually r ha,
    eventually_ge_atTop (12:ℕ)] with N hM hN D L hL
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0 < N by omega)
  have hD : 0<lowerCommonD N := by
    have hco := wheel_integerCut_corridor hN (show 0 ≤ sharedCutEta by norm_num [sharedCutEta])
      (show sharedCutEta ≤ 1/2 by norm_num [sharedCutEta]) (lowerCommonSteps N) le_rfl
    rw [lowerCommonD_matches_wheelDensity,wheel_completeMass_choose]
    exact (Real.rpow_pos_of_pos hN0 _).trans_le hco.2.2.1
  have hP : 0 < L*(N:ℝ)*(lowerCommonD N)^(r+3) := by positivity
  have hf (g) : 0 ≤ effectivePhysicalClosedPathScore N r D g := by
    unfold effectivePhysicalClosedPathScore
    split <;> positivity
  have hUp : guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
      (fun g => (effectivePhysicalClosedPathScore N r D g)^1) (lowerCommonSteps N) 0
      (physicalCompleteGraph N) ≤ 2*(N:ℝ)*(lowerCommonD N)^(r+3) := by
    simpa using hM D
  refine (guardedHostMean_markov_power _ _ _ hf _ _ hP 1 _ _ _ hUp).trans_eq ?_
  rw [pow_one]
  field_simp [hD.ne',hN0.ne',hL.ne']; ring

#print axioms effective_short_physical_paths_prefix_tail_eventually
end
end JSP960.TrueFourCycle

