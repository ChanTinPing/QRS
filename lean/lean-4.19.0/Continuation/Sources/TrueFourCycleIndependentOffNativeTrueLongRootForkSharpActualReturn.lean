module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkSharpPhysicalRows
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- Relative return on the literal sharpened accepted host. The old
wheel guard supplies the residual power; the independent sharpened
same-grid live-row guard supplies the principal linear error. -/
theorem off_long_root_sharp_actual_return {a : ℝ} (ha : 0<a) (haε : a/4≤2*sharedCutEta) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∀ G,
      t4ActualGood N a i G → G.Sublist (physicalCompleteGraph N) →
      sharedBFLBeforeStrips N canonicalBFLM longInjectiveGamma i G →
      ∀ (x : GraphVertex G) (K m : ℕ),0<K→K≤ m→
      let h := sharedBFLD N i
      let δ := longInjectiveDelta N i
      let d := (Fintype.card (effectivePhysicalSpoke G x):ℝ)
      let C := (K:ℝ)*Real.exp 1+3^K
      let err := ((N:ℝ)^(-a)+(N:ℝ)^(-(a/(8*((2^(37:ℕ):ℕ):ℝ)))))^K
      δ≤1→(m:ℝ)*δ≤1→∀ u v : effectivePhysicalSpoke G x,
      |d*((effectivePhysicalLink G x h)^m) u v-1|≤
        (d*err+C*δ+(K:ℝ)*(Real.exp 1*(C*δ)))*
          (1+((m-K:ℕ):ℝ)*δ*Real.exp 1)+((m-K:ℕ):ℝ)*δ*Real.exp 1 := by
  filter_upwards [off_long_root_actual_residual_power ha haε,eventually_ge_atTop (12:ℕ)] with N hResidual hN
  intro i hi G h4 hG hSharp x K m hK hKm h δ d C err h1 hSmall u v
  letI := effective_physical_spoke_nonempty G x
  have hEq : h=wheelCutDensity N (lowerCommonM₀ N) i := by
    change sharedBFLD N i=_
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  have hh : 0<h := by
    unfold h sharedBFLD
    exact mul_pos (by exact_mod_cast (show 0<N by omega))
      (pow_pos (longInjective_density_pos hN hi) _)
  have hRow := off_long_root_actual_sharp_physical_rows N i hN G hG hSharp x
  have hδ : 0≤δ := (abs_nonneg _).trans (hRow u)
  have hP (u v : effectivePhysicalSpoke G x) : 0≤effectivePhysicalLink G x h u v := by
    unfold effectivePhysicalLink
    split
    · exact inv_nonneg.mpr hh.le
    · exact le_rfl
  apply off_long_root_sharp_return (effectivePhysicalLink G x h) δ err hδ h1 (by unfold err; positivity)
    hP (off_long_root_actual_physical_link_symm G x h) hRow K m hK hKm hSmall _ u v
  intro u v
  rw [hEq]
  exact hResidual i hi G h4 x K u v

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
