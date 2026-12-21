module

public import TrueFourCycleEffectiveShortOccupiedPathCount
public import BookPrivateCavitySameMStaticPositiveT4Endpoint
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset Filter
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM
open JSP960.BookSingleSurvival.SpreadFromGuard
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators Topology
noncomputable section

theorem effective_wheel_mean_from_spread (N r : ℕ) (T : Finset Offer)
    (good : ℕ→Graph→Prop) (G : Graph) (n : ℕ) {p S : ℝ}
    (hp : 0≤p) (hS : 0≤S)
    (hSpread : ∀ F : Finset Edge,F.card=2*(r+3) → guardedSeedSurvival T F good n 0 G ≤ S*p^F.card) :
    guardedHostMean T good (effectiveCountOccupiedWheels N r) n 0 G≤S*N*((N:ℝ)*p^2)^(r+3) := by
  unfold effectiveCountOccupiedWheels
  rw [guardedHostMean_finite_sum]
  simp_rw [guardedHostMean_seed]
  calc
    _ ≤ ∑ _ : effectiveWheelRoster N r,S*p^(2*(r+3)) := by
      refine Finset.sum_le_sum fun w _=>?_
      have h := hSpread (effectiveWheelRosterEdges w) (effective_wheel_roster_size w)
      simpa only [effective_wheel_roster_size] using h
    _ ≤ ((N:ℝ)^(r+4))*(S*p^(2*(r+3))) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast effective_wheel_roster_card N r) (by positivity)
    _ = _ := by rw [mul_pow,←pow_mul,pow_succ']; ring

theorem effective_short_wheels_native_prefix_mean (N r : ℕ) (hN : 12≤N) (a : ℝ) :
    let H := lowerCommonSteps N
    let m₀ := lowerCommonM₀ N
    let Y := (N:ℝ)^(2*sharedCutEta)
    let δ := (N:ℝ)^(-a)
    let cap := 2*(r+3)
    let S := uniformSpreadMultiplier cap H Y δ m₀
    spreadLoss cap Y δ≤1 →
    guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a) (effectiveCountOccupiedWheels N r)
      H 0 (physicalCompleteGraph N)≤S*N*(lowerCommonD N)^(r+3) := by
  intro H m₀ Y δ cap S hLoss
  have hx : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hCorr := wheel_integerCut_corridor hN (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) H le_rfl
  rw [←wheel_completeMass_choose,←lowerCommonM₀_matches_completeMass] at hCorr
  have hm : 0 < m₀-3*(H:ℝ) := (div_pos (Real.rpow_pos_of_pos hx _) (by norm_num)).trans_le hCorr.1
  have hY : 0 < Y := Real.rpow_pos_of_pos hx _
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hp : 0≤(m₀-3*(H:ℝ))/m₀ := div_nonneg hm.le (hm.le.trans hCorr.2.1)
  have hSpread := uniform_spread_from_tracking (physicalCompleteOffers N) (t4ActualGood N a)
    (physicalCompleteGraph N) cap H m₀ Y δ hm hY hδ hLoss
    (t4_actual_good_rows N hN a)
  have hD : lowerCommonD N=(N:ℝ)*((m₀-3*(H:ℝ))/m₀)^2 := by
    rw [lowerCommonD_matches_wheelDensity,←lowerCommonM₀_matches_completeMass]
    rfl
  rw [hD]
  exact effective_wheel_mean_from_spread N r _ _ _ H hp (Real.exp_nonneg _)
    (fun F hF=>hSpread F (le_of_eq hF))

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
end
end JSP960.TrueFourCycle

