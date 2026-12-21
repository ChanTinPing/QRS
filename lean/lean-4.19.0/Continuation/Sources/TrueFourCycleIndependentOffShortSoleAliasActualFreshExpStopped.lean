module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshRelaxationStopped
public import TrueFourCycleIndependentOffShortSoleAliasActualFreshLeadingStopped
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- Put the infinite exponential column error under the same
accepted-prefix stopped measure, with the same actual fresh field. -/
theorem off_short_fresh_actual_exp_tail_stopped (L a b : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∀ (d : ℕ) (base : Offer) (shared : Bool),
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    let S := degreeGateNormHorizon h
    let q := degreeGateModelQ h 1
    let ζ := offShortReleaseStripe N i
    let J := offShortReleaseCutoff L N
    1≤h → 0≤ζ → ζ*S≤1 →
    guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
      (fun G=>∑ e : CutEdge G,
        |offShortFreshActualRelaxedRoot N d L a b J G base shared h e-
          offShortFreshFixedInfiniteRoot N d L a b G base shared h e|)
      i 0 (physicalCompleteGraph N) ≤
      6*q*((N:ℝ)*h)*((a+b).choose a:ℝ)*S^(1+a+b)*
        ((2:ℝ)⁻¹^J*(9*Real.exp 4)*h^2) := by
  filter_upwards [off_short_actual_fresh_positive_ports_stopped a b,
    eventually_ge_atTop (12:ℕ)] with N hPorts hN
  intro i hi d base shared h S q ζ J hh hζ hSmall
  have hp : 0<h := by linarith
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hp).le
  let D := (2:ℝ)⁻¹^J*(9*Real.exp 4)*h^2
  let A := h*h⁻¹^(1+a+b)*((a+b).choose a:ℝ)/((a+b).factorial:ℝ)
  let C := q*S^(1+a+b)*A*D
  have hA : 0≤A := by unfold A; positivity
  have hC : 0≤C := by unfold C q degreeGateModelQ D; positivity
  let P (G : Graph) := (offShortFreshActualUnmarkedPorts N d L a b G base shared).card
  refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N)
    (offShortReleaseGood N) _ (fun G=>C*(P G:ℝ)) 0 i (physicalCompleteGraph N) ?_).trans ?_
  · intro G hg
    have hG : offShortReleaseGood N i G := by simpa using hg
    refine (off_short_fresh_actual_root_kernel_tail N d L a b J G base shared h ζ hh hζ hSmall
      (off_short_release_actual_trunk_row hN i G hG)).trans_eq ?_
    simp only [offShortFreshFixedForcing,if_pos rfl]
    change q*S*(∑ f : CutEdge G,S^(a+b)*
      |A*((offShortFreshActualPortsAtPivot N d L a b G base shared f).card:ℝ)|)*D=_
    simp only [abs_mul,abs_of_nonneg hA,Nat.abs_cast,←Finset.mul_sum,
      ←Nat.cast_sum,off_short_fresh_ports_sum_pivot]
    unfold C P
    rw [show 1+a+b=(a+b)+1 by omega,pow_succ]
    ring
  · rw [guardedHostMean_mul]
    refine (mul_le_mul_of_nonneg_left (hPorts i hi d L base shared) hC).trans ?_
    have hCancel : h⁻¹^(1+a+b)*h^(1+a+b)=1 := by
      rw [←mul_pow,inv_mul_cancel₀ hp.ne',one_pow]
    have hFactor : (1:ℝ)≤((a+b).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (a+b)
    calc
      _ = (6*q*((N:ℝ)*h)*((a+b).choose a:ℝ)*S^(1+a+b)*D)*
            (h⁻¹^(1+a+b)*h^(1+a+b))/((a+b).factorial:ℝ) := by unfold C A; ring
      _ ≤ _ := by
        rw [hCancel,mul_one]
        apply div_le_self
        · unfold D q degreeGateModelQ; positivity
        · exact hFactor

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
