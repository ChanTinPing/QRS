module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshExpStopped
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

def offShortFreshStoppedWidth (L B a b N i : ℕ) : ℝ :=
  let h := wheelCutDensity N (lowerCommonM₀ N) i
  let S := degreeGateNormHorizon h
  let q := degreeGateModelQ h 1
  let ζ := offShortReleaseStripe N i
  let η := offShortReleaseRelativeEta N i
  let J := offShortReleaseCutoff L N
  6*q*((N:ℝ)*h)*((a+b).choose a:ℝ)*S^(1+a+b)*
    ((N:ℝ)^offShortReleaseV/((a+b).factorial:ℝ)+
      (3*Real.exp 2)*(2*h*η+ζ*h+(offShortReleaseOldCap L N:ℝ))+
      offShortReleaseRelaxationPrice B L N h ζ+
      (2:ℝ)⁻¹^J*(9*Real.exp 4)*h^2)

/-- Sum the literal four stopped row moments. Only deterministic grid
inequalities are passed in, not graph or probability estimates. -/
theorem off_short_fresh_actual_root_row_stopped (L B a b : ℕ) (ha : a≤L) (hb : b≤L) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∃ D : ℕ,
    ∀ d≥D+offShortReleaseCutoff L N+1,∀ (base : Offer) (shared : Bool) (dial : ℝ),
    dial∈Icc (0:ℝ) 1 →
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    let S := degreeGateNormHorizon h
    let ζ := offShortReleaseStripe N i
    let δ := (N:ℝ)^(-offDeepA)
    1≤h → 0≤ζ → ζ*S≤1 → δ≤1 → 2*δ*S≤1 →
    guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
      (fun G=>∑ e : CutEdge G,|offShortFreshActualRootRow N d L B a b G base shared e dial|)
      i 0 (physicalCompleteGraph N)≤offShortFreshStoppedWidth L B a b N i := by
  have hv : 0<offShortReleaseV := off_short_release_exponents.1
  filter_upwards [off_short_fresh_actual_name_debt_stopped L a b,
    off_short_fresh_actual_relaxation_stopped L a b B ha hb,
    off_short_fresh_actual_exp_tail_stopped L a b,
    off_short_actual_fresh_infinite_root_stopped hv a b] with N hName hRelax hExp hLead
  intro i hi
  obtain ⟨D,hD⟩ := hName i hi
  refine ⟨D,?_⟩
  intro d hd base shared dial hDial h S ζ δ hh hζ hSmall hδ hδS
  let J := offShortReleaseCutoff L N
  let F (G : Graph) (e : CutEdge G) := offShortFreshActualRootRow N d L B a b G base shared e dial
  let A (G : Graph) (e : CutEdge G) := offShortFreshActualRestoredRoot N d L B a b G base shared h e
  let R (G : Graph) (e : CutEdge G) := offShortFreshActualRelaxedRoot N d L a b J G base shared h e
  let I (G : Graph) (e : CutEdge G) := offShortFreshFixedInfiniteRoot N d L a b G base shared h e
  refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N)
    (offShortReleaseGood N) _ (fun G=>(∑ e : CutEdge G,|I G e|)+
      (∑ e : CutEdge G,|F G e-A G e|)+(∑ e : CutEdge G,|A G e-R G e|)+
      (∑ e : CutEdge G,|R G e-I G e|)) 0 i (physicalCompleteGraph N) ?_).trans ?_
  · intro G _
    simp only [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    let x := F G e
    let y := A G e
    let z := R G e
    let w := I G e
    change |x|≤|w|+|x-y|+|y-z|+|z-w|
    conv_lhs => rw [show x=w+(x-y)+(y-z)+(z-w) by ring]
    exact (abs_add_le _ _).trans (add_le_add_right ((abs_add_le _ _).trans
      (add_le_add_right (abs_add_le _ _) _)) _)
  · rw [degree_gate_guarded_mean_add,degree_gate_guarded_mean_add,degree_gate_guarded_mean_add]
    have hA := hD d hd B base shared dial hDial
    have hR := hRelax i hi d base shared (show J<d by dsimp [J]; omega) hh hζ hSmall hδ hδS
    have hI := hExp i hi d base shared hh hζ hSmall
    have hM := hLead i hi d L base shared
    refine (add_le_add (add_le_add (add_le_add hM hA) hR) hI).trans_eq ?_
    unfold offShortFreshStoppedWidth
    dsimp only [h,S,ζ,J]
    rw [show a+b+1=1+a+b by omega]
    ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
