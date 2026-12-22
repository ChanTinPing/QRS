module

public import TrueFourCycleFreshShortNativeSignedColumns
public import TrueFourCycleIndependentOffFreshShortFieldSemigroup
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset MeasureTheory NormedSpace JSP960.TerminalDegreeAdaptive
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Topology Classical BigOperators
noncomputable section

theorem off_fresh_short_native_signed_transport {v : ℝ} (hv : 0<v) :
    ∀ᶠ N : ℕ in atTop,∀ i G,offDeepWheelGood N i G →
      let D := wheelCutDensity N (lowerCommonM₀ N) i
      let S := degreeGateNormHorizon D
      let T := liveProposals (physicalCompleteOffers N) G
      let hw : ∀ τ∈T, Eligible G τ := fun _ h=> (Finset.mem_filter.mp h).2
      let K (u : ℝ) : Matrix (CutEdge G) (CutEdge G) ℝ := fun e f =>
        (exp ((-(S-u)) • physicalTransition G T hw D)) (Pi.single f 1) e
      0≤S →
      ∀ M (g : ℕ→CutEdge G→ℝ),
        (∑ e, |∫ u in (0:ℝ)..S,∑ f,K u e f*(∑ m∈range M,(-u)^m*g m f)|) ≤
          (N:ℝ)^v*S*(∑ m∈range M,S^m*(∑ f,|g m f|)) := by
  filter_upwards [off_fresh_short_native_signed_columns hv] with N hCol
  intro i G hGood D S T hw K hS M g
  apply off_fresh_short_local_field_integral_bound S ((N:ℝ)^v) hS (by positivity) M K g
  · intro u hu e
    have ht : S-u∈Set.Icc 0 S := ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩
    exact hCol i G hGood (S-u) ht e
  · intro e f
    let A := physicalTransition G T hw D
    have hExp : Continuous (fun T₀ : (CutEdge G → ℝ) →L[ℝ] (CutEdge G → ℝ) => exp T₀) :=
      continuous_iff_continuousAt.mpr fun T₀ => (exp_analytic (𝕂 := ℝ) T₀).continuousAt
    have hE : Continuous (fun u : ℝ=>exp ((-(S-u)) • A)) :=
      hExp.comp (((continuous_const.sub continuous_id).neg).smul continuous_const)
    exact (continuous_apply e).comp (hE.clm_apply continuous_const)

end
end JSP960.TrueFourCycle
