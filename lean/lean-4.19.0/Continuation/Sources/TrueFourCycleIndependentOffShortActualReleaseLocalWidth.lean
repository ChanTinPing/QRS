module

public import TrueFourCycleIndependentOffShortTrueRerootNormalizedCount
public import TrueFourCycleIndependentOffShortActualTransportLocalL1
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival.Timeline
open scoped Classical BigOperators Topology
noncomputable section

def offShortReleaseLocalWidth (l r : ℕ) : ℝ :=
  let u := l+1+r
  3 * 2^(u+1) * (((u:ℝ)+2)^2 + ((l+2)*(r+2)*u:ℕ)*((u:ℝ)+2)^3) * 2^u

/-- Actual normalized marked width, without an abstract count or row cap. -/
theorem off_short_release_actual_normalized_local_width {a c : ℝ}
    (hc : 0<c) (hca : 6*c≤a) (haε : a≤2*sharedCutEta) (hcm : 6*c≤1/2)
    (l r : ℕ) (base : Offer) :
    ∀ᶠ N : ℕ in atTop, ∀ i≤lowerCommonSteps N, ∀ d : ℕ,
      let h := wheelCutDensity N (lowerCommonM₀ N) i
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (fun G=>h⁻¹^(l+1+r)*((degreeGateNativeMarkedSector N d (l+1) (r+1) 1 G).card:ℝ))
        i 0 (physicalCompleteGraph N)≤offShortReleaseLocalWidth l r*((N:ℝ)*h) := by
  have ha : 0<a := by linarith
  have hReal : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [off_short_actual_local_reroot_roster_price hc hca haε hcm l r,
    hReal.eventually (degree_gate_actual_temporal_numbers ha),
    eventually_ge_atTop (12:ℕ)] with N hCount hNum hN
  intro i hi d h
  let W := degreeGateRowRounded (N:ℝ) a h
  let u := l+1+r
  let A : ℝ := 2^(u+1) * (((u:ℝ)+2)^2 + ((l+2)*(r+2)*u:ℕ)*((u:ℝ)+2)^3)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hN0 : (0:ℝ)<N := by linarith
  have hD := wheel_integerCut_corridor hN (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) i hi
  have hLo : (N:ℝ)^a≤h := (Real.rpow_le_rpow_of_exponent_le hN1 haε).trans hD.2.2.1
  have hh : 0<h := (Real.rpow_pos_of_pos hN0 _).trans_le hLo
  have hW : (W:ℝ)≤2*h := (hNum h hLo hD.2.2.2).2.2.1
  have hA : 0≤A := by unfold A; positivity
  have hFactor : 1+2*(N:ℝ)^(-c)≤3 := by
    have hp := Real.rpow_le_rpow_of_exponent_le hN1 (show -c≤0 by linarith)
    rw [Real.rpow_zero] at hp
    linarith
  have hd := hCount i hi d base
  have hCount' : guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
      (fun G=>((degreeGateNativeMarkedSector N d (l+1) (r+1) 1 G).card:ℝ))
      i 0 (physicalCompleteGraph N)≤(3*A)*((N:ℝ)*h)*(W:ℝ)^u := by
    refine hd.trans ?_
    change A*((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*
      (degreeAuxMass N i/degreeAuxMass N 0)^2*(W:ℝ)^u)≤_
    have hEq : (N:ℝ)^2*(degreeAuxMass N i/degreeAuxMass N 0)^2=(N:ℝ)*h := by
      rw [show h=wheelCutDensity N (lowerCommonM₀ N) i by rfl,degree_gate_density_physical_prefix]
      ring
    calc
      _ = (A*((N:ℝ)*h)*(W:ℝ)^u)*(1+2*(N:ℝ)^(-c)) := by calc
        _ = A*((1+2*(N:ℝ)^(-c))*((N:ℝ)^2*(degreeAuxMass N i/degreeAuxMass N 0)^2)*(W:ℝ)^u) := by ring
        _ = _ := by rw [hEq]; ring
      _ ≤ (A*((N:ℝ)*h)*(W:ℝ)^u)*3 := mul_le_mul_of_nonneg_left hFactor (by positivity)
      _ = _ := by ring
  have hb := off_short_normalize_actual_local_width N i d l r a (3*A) h W hh
    (Nat.cast_nonneg _) hW (by positivity) hCount'
  exact hb.trans_eq (by dsimp only [A,u,offShortReleaseLocalWidth]; ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
