module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshInfiniteRoot
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory NormedSpace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw
open JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology Interval
noncomputable section

/-- Apply actual fixed-wheel spread to the leading signed fresh
root vector on the very same stopped accepted history. The
negative trunk pays N^v, where the crude absolute trunk would
have paid h. -/
theorem off_short_actual_fresh_infinite_root_stopped {v : ℝ} (hv : 0<v)
    (a b : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∀ d L : ℕ,
      ∀ base : Offer,∀ shared : Bool,
      let h := wheelCutDensity N (lowerCommonM₀ N) i
      let S := degreeGateNormHorizon h
      let q := degreeGateModelQ h 1
      guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
        (fun G=>∑ e : CutEdge G,|offShortFreshFixedInfiniteRoot N d L a b G base shared h e|)
        i 0 (physicalCompleteGraph N) ≤
          6*q*(N:ℝ)^v*S^(a+b+1)*(((a+b).choose a:ℝ)/((a+b).factorial:ℝ))*((N:ℝ)*h) := by
  filter_upwards [off_short_fresh_actual_infinite_root_l1 hv a b,
    off_short_actual_fresh_positive_ports_stopped a b,eventually_ge_atTop (12:ℕ)] with N hRoot hPorts hN
  intro i hi d L base shared h S q
  have hi' : i≤actualCut offDeepEta N := by
    have hiCut := hi
    norm_num [lowerCommonSteps,sharedCutEta,offDeepEta] at hiCut ⊢
    exact hiCut
  have hh₀ := (wheel_integerCut_corridor hN (show 0≤offDeepEta by norm_num [offDeepEta])
      (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hi').2.2.1
  have hN₀ : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hh : 0<h := (Real.rpow_pos_of_pos hN₀ _).trans_le hh₀
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hh).le
  have hq : 0≤q := by unfold q degreeGateModelQ; positivity
  let P (G : Graph) := (offShortFreshActualUnmarkedPorts N d L a b G base shared).card
  let A := h*h⁻¹^(1+a+b)*((a+b).choose a:ℝ)/((a+b).factorial:ℝ)
  let C := q*(N:ℝ)^v*S^(a+b+1)*A
  have hA : 0≤A := by unfold A; positivity
  have hC : 0≤C := by unfold C; positivity
  refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N)
    (offShortReleaseGood N) _ (fun G=>C*(P G:ℝ)) 0 i (physicalCompleteGraph N)
    (fun G hg=>?_)).trans ?_
  · have hg' : offShortReleaseGood N i G := by simpa using hg
    refine (hRoot i G hg'.1 d L base shared hS hq).trans_eq ?_
    rw [Finset.sum_eq_single_of_mem (a+b) (Finset.mem_range.mpr (Nat.lt_succ_self _))]
    · simp only [offShortFreshFixedForcing,if_pos rfl]
      change q*((N:ℝ)^v*S*(S^(a+b)*(∑ f : CutEdge G,
        |A*((offShortFreshActualPortsAtPivot N d L a b G base shared f).card:ℝ)|)))=_
      simp only [abs_mul,abs_of_nonneg hA,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),←Finset.mul_sum,
        ←Nat.cast_sum,off_short_fresh_ports_sum_pivot]
      unfold C P
      rw [pow_succ]
      ring
    · intro m hm hne
      simp [offShortFreshFixedForcing,hne]
  · rw [guardedHostMean_mul]
    refine (mul_le_mul_of_nonneg_left (hPorts i hi d L base shared) hC).trans_eq ?_
    have hInv : h⁻¹^(1+a+b)*h^(1+a+b)=1 := by rw [←mul_pow,inv_mul_cancel₀ hh.ne',one_pow]
    unfold C A
    calc
      _ = (6*q*(N:ℝ)^v*S^(a+b+1)*(((a+b).choose a:ℝ)/((a+b).factorial:ℝ))*((N:ℝ)*h))*
          (h⁻¹^(1+a+b)*h^(1+a+b)) := by ring
      _ = _ := by rw [hInv,mul_one]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
