module

public import TrueFourCycleEffectiveOccupiedChordPowerDecay
public import TrueFourCycleEffectiveMixedActualGuardLoss
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Filter
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookPrivateCavity.SameM JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 1350000 in
theorem effective_growing_chord_roster_sum_mean {A a : ℝ} (hA : 0≤A) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, ∀ R : ℕ, ((2*(R+3)+1:ℕ):ℝ)≤A*(Real.log (N:ℝ))^2 →
      let h := lowerCommonD N
      let H := lowerCommonSteps N
      let p := lowerCommonP N
      ∀ C : ℝ,0≤C →
      ∀ w : (r : ℕ)→Graph→effectiveWheelChordRoster N r→ℝ,
      (∀ r<R,∀ G x, |w r G x|≤C/h^(r+2)) →
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (fun G=>∑ r∈range R,∑ x,hostSeedIndicator (effectiveWheelChordEdges x) G*|w r G x|)
        H 0 (physicalCompleteGraph N) ≤ 2*(R:ℝ)*((R+3:ℕ):ℝ)^2*(N:ℝ)*h*p*C := by
  filter_upwards [effective_growing_weighted_chord_prefix_mean hA ha,
    eventually_ge_atTop (12:ℕ)] with N hMean hN
  intro R hR h H p C hC w hW
  have hCorr := integer_cut_polynomial_corridor
    (show 0≤sharedCutEta by norm_num [sharedCutEta]) (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hN
  have hp : 0≤p := (Real.rpow_nonneg (Nat.cast_nonneg N) _).trans hCorr.1
  have hh : 0≤h := (Real.rpow_nonneg (Nat.cast_nonneg N) _).trans hCorr.2.2.1
  rw [guardedHostMean_finite_sum]
  calc
    _ ≤ ∑ r∈range R,2*((R+3:ℕ):ℝ)^2*(N:ℝ)*h*p*C := by
      apply Finset.sum_le_sum
      intro r hr
      have hrR := Finset.mem_range.mp hr
      have hSize : ((2*(r+3)+1:ℕ):ℝ)≤A*(Real.log (N:ℝ))^2 := by
        exact le_trans (by exact_mod_cast (show 2*(r+3)+1≤2*(R+3)+1 by omega)) hR
      have h := hMean r hSize C hC (w r) (hW r hrR)
      refine h.trans ?_
      have hs : ((r+3:ℕ):ℝ)≤((R+3:ℕ):ℝ) := by exact_mod_cast (show r+3≤R+3 by omega)
      gcongr
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

#print axioms effective_growing_chord_roster_sum_mean
end
end JSP960.TrueFourCycle

