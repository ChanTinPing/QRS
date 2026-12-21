module

public import TrueFourCycleIndependentOffShortCanonicalInjectivitySplit
public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualLimitBound
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TrueFourCycle JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators Topology
noncomputable section

/-- Count the original local one-shared-face atlas on the true host.
Here l,r are only short local arm lengths, not full raw lengths. -/
theorem off_short_actual_local_reroot_roster_price {a c : ℝ}
    (hc : 0<c) (hca : 6*c≤a) (haε : a≤2*sharedCutEta) (hcm : 6*c≤1/2)
    (l r : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∀ d : ℕ,∀ _base : Offer,
      let u := l+1+r
      let h := wheelCutDensity N (lowerCommonM₀ N) i
      let L := degreeGateRowRounded (N:ℝ) a h
      let p := degreeAuxMass N i/degreeAuxMass N 0
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (fun G => ((degreeGateNativeMarkedSector N d (l+1) (r+1) 1 G).card:ℝ))
        i 0 (physicalCompleteGraph N) ≤
      2^(u+1) * (((u:ℝ)+2)^2 + ((l+2)*(r+2)*u:ℕ)*((u:ℝ)+2)^3) *
        ((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*(L:ℝ)^u) := by
  let u := l+1+r
  let K : ℝ := 2+2*(u:ℝ)
  have ha : 0<a := by linarith
  have hReal : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [degree_gate_combined_sector_guarded_mean hc hca (hca.trans haε) hcm K,
    hReal.eventually (degree_gate_actual_temporal_numbers ha),
    (Real.tendsto_log_atTop.comp hReal).eventually_ge_atTop 1,
    eventually_ge_atTop (12:ℕ)] with N hCount hNum hLog hN
  intro i hi d base u' h L p
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hD := wheel_integerCut_corridor hN (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) i hi
  have hLo : (N:ℝ)^a≤h := (Real.rpow_le_rpow_of_exponent_le hN1 haε).trans hD.2.2.1
  obtain ⟨hL,hHL,_,_,_,_,_,_,_,_⟩ := hNum h hLo hD.2.2.2
  change 1 ≤ Real.log (N:ℝ) at hLog
  have hWin : 2+2*(u:ℝ)≤K*(Real.log (N:ℝ))^2 := by
    change K≤K*(Real.log (N:ℝ))^2
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left (show 1≤(Real.log (N:ℝ))^2 by nlinarith) (by positivity : 0≤K))
  have hp : (N:ℝ)*p^2≤L := (degree_gate_density_physical_prefix N i).symm ▸ hHL
  have hBound := hCount i hi (l+1) (r+1) 1 (by omega)
  simp only [Nat.add_sub_cancel] at hBound
  have hPaid := hBound hWin L hL hp
  refine (degree_gate_guarded_mean_mono_terminal (physicalCompleteOffers N) (t4ActualGood N a)
    _ _ i 0 (physicalCompleteGraph N) (fun G _ => ?_)).trans hPaid
  exact_mod_cast Finset.card_le_card
    (degree_gate_native_marked_sector_subset N d (l+1) (r+1) 1 G base)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
