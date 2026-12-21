module

public import TrueFourCycleIndependentOffPortableNativeClock
public import TerminalDegreeLateEnergyThinPredictorSemigroup
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set NormedSpace
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut
open scoped Classical Topology BigOperators
noncomputable section

/-- Same physical H for spectral, row and analytic inputs. Its hypotheses
separate the actual guards from numerical smallness and keep b fixed. -/
theorem off_portable_same_cut_gate_factors {η γ a v : ℝ} (M j : ℕ)
    (hM : 3≤M) (hη : 0≤η) (hη1 : η≤1/2) (hMcut : 1/(M:ℝ)≤η)
    (ha : 0<a) (hv : 0<v) (haη : a/4≤2*η)
    (hj : 3≤2^(j+1)) (hSize : 1≤(2*η)*((2^j-1:ℕ):ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ i : ℕ, ∀ G : Graph,
    portableBFLBeforeStrips η N M γ i G →
    portableLiveRowGuard η N ((N:ℝ)^(-a)) i G →
    wheelGuard N (actualCut η N) (2^(j+1)-3) (lowerCommonM₀ N) ((N:ℝ)^(-a/4)) i G →
    let h := sharedBFLD N i
    let R := degreeGateNormHorizon h
    let δ := bflSignedWeight M 1 0*sharedBFLζ N M γ i
    let P := (N:ℝ)^v
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ q∈T,Eligible G q := fun _ hq=>(mem_filter.mp hq).2
    ∀ (X ζ : ℝ),1≤X→R≤X→P≤X→δ≤1→δ≤ζ→1/h≤ζ→3200*X^2*(1000*X^3*ζ)≤1→
    ∀ (τ : CutFace T) (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge G) (CutFace T))),
    Tendsto ((physicalCatalog G T hw).degreeGateParameterContinuousDepth τ) atTop (𝓝 M) →
    ∀ s₀ : ℝ,0≤s₀→s₀<R→∀ b ∈ Icc (0:ℝ) 1,
    let C := physicalCatalog G T hw
    let Z := C.degreeGateParameterClampedLog M h s₀
    let Y := degreeGateParameterClampedHit M h s₀
    (∀ s∈Icc 0 s₀,∀ e,|(Z s e).v b|≤500*X^3*ζ) ∧
    (∀ s∈Icc 0 s₀,∀ e q,q∈C.offers e→
      (0≤(Y s e q).v b ∧ |(Y s e q).v b|≤8*R/h ∧ (Y s e q).v b≤1/2) ∧
      |Real.exp ((C.degreeGateParameterFaceExponent (Z s) (Y s) e q).v b)|≤2 ∧
      |Real.exp ((C.degreeGateParameterFaceExponent (Z s) (Y s) e q).v b)-1|≤2200*X^3*ζ ∧
      |Real.exp ((C.degreeGateParameterBranchExponent (Z s) (Y s) e q).v b)|≤2 ∧
      |Real.exp ((C.degreeGateParameterBranchExponent (Z s) (Y s) e q).v b)-1|≤2200*X^3*ζ) := by

  filter_upwards [degree_gate_portable_actual_prefix_semigroup ha hv hη hη1 haη j hj hSize,
    eventually_ge_atTop (12:ℕ)] with N hSG hN
  intro i G hG hL hW h R δ P T hw
  have hi : i≤actualCut η N := hG.1
  have hEq : h=wheelCutDensity N (lowerCommonM₀ N) i := by
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  have hh : 0<h := by
    have hB := wheel_integerCut_corridor hN hη hη1 i hi
    rw [hEq]
    exact (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _).trans_le hB.2.2.1
  have hδ : 0≤δ := mul_nonneg (by unfold bflSignedWeight; positivity)
    (portableBFL_zeta_bound (γ:=γ) hN hi hη hη1 hMcut).1.le
  have hP : 0≤P := by dsimp [P]; positivity
  have hRows := off_portable_catalogue_normalized_row G hN hM hη hη1 hMcut hG
  have hSem : ∀ t∈Icc 0 (degreeGateNormHorizon h),
      ‖exp ℝ ((-t) • physicalTransition G T hw h)‖≤P := by
    intro t ht
    obtain ⟨e,he⟩ := (portableBFL_state_live hN hM hη hη1 hMcut hG).2.2.1
    let w : CutEdge G := ⟨e,he⟩
    rw [hEq] at ht ⊢
    exact hSG i hi G hL hW w t ht
  exact off_degree_gate_portable_moving_baseline G T hw h δ P hh hδ hP hRows hSem

#print axioms off_portable_same_cut_gate_factors
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
