module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshKeyMassStopped
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalInvariants
open scoped Classical BigOperators Topology
noncomputable section

def offShortFreshKeptDepths (J B a b : ℕ) : Finset ℕ :=
  (range J).filter fun k=>B≤k ∧ k+1+a+b≤J

def offShortFreshActualRootRow
    (N d L B a b : ℕ) (G : Graph) (base : Offer) (shared : Bool)
    (e : CutEdge G) (dial : ℝ) : ℝ :=
  ∑ k∈offShortFreshKeptDepths (offShortReleaseCutoff L N) B a b,
    ∑ z∈offShortFreshActualRootSelected N d k a b L B G base shared e,
      degreeGateNativeMarkedCoefficient N d G 1 dial z

def offShortFreshActualRestoredRoot
    (N d L B a b : ℕ) (G : Graph) (base : Offer) (shared : Bool)
    (h : ℝ) (e : CutEdge G) : ℝ :=
  ∑ k∈offShortFreshKeptDepths (offShortReleaseCutoff L N) B a b,
    ((offShortFreshActualFixedRootKeys N d k a b L B G base shared e).card:ℝ)*h*
      ((-1:ℝ)^(k+1+a+b)*(degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1))

/-- Calibrate and restore complete fresh names on the exact accepted-prefix
law. Absolute values are applied after all marks in each root agree. -/
theorem off_short_fresh_actual_name_debt_stopped (L a b : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    let S := degreeGateNormHorizon h
    let q := degreeGateModelQ h 1
    let K := 2*h*offShortReleaseRelativeEta N i+offShortReleaseStripe N i*h+
      (offShortReleaseOldCap L N:ℝ)
    ∃ D : ℕ,∀ d≥D+offShortReleaseCutoff L N+1,
    ∀ (B : ℕ) (base : Offer) (shared : Bool) (dial : ℝ),dial∈Icc (0:ℝ) 1 →
    guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
      (fun G=>∑ e : CutEdge G,|offShortFreshActualRootRow N d L B a b G base shared e dial-
        offShortFreshActualRestoredRoot N d L B a b G base shared h e|)
      i 0 (physicalCompleteGraph N) ≤
      (K*q)*(18*Real.exp 2*((a+b).choose a:ℝ)*S^(1+a+b)*((N:ℝ)*h)) := by
  have hv := off_short_release_exponents.1
  have hv5 : 5*offShortReleaseV<offDeepGamma := by
    norm_num [offShortReleaseV,offDeepEta,offDeepGamma,offDeepM]
  filter_upwards [off_short_fresh_actual_root_name_error L,
    off_short_fresh_actual_key_mass_stopped L a b,off_short_release_actual_eta L,
    off_fresh_short_deep_gradient_parameters hv hv5] with N hName hMass hEta hNum
  intro i hi h S q K
  obtain ⟨D,hD⟩ := hName i hi
  refine ⟨D,?_⟩
  intro d hd B base shared dial hDial
  have hi' : i≤JSP960.BookSingleSurvival.IntegerCut.actualCut offDeepEta N := by
    have hiCut := hi
    norm_num [lowerCommonSteps,sharedCutEta,offDeepEta] at hiCut ⊢
    exact hiCut
  have hEq : sharedBFLD N i=h := by
    change sharedBFLD N i=wheelCutDensity N (lowerCommonM₀ N) i
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  obtain ⟨_,_,hh,hInv,_,_,_⟩ := hNum i hi'
  rw [hEq] at hh hInv
  have hh' : 0<h := by linarith
  have hζ : 0≤offShortReleaseStripe N i :=
    (div_nonneg (by norm_num) hh'.le).trans hInv
  have hη : 0≤offShortReleaseRelativeEta N i := (hEta i hi).2.2.1
  have hK : 0≤K := add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hh'.le) hη) (mul_nonneg hζ hh'.le))
    (Nat.cast_nonneg _)
  have hq : 0≤q := by unfold q degreeGateModelQ; positivity
  let mass (G : Graph) : ℝ :=
    ∑ e : CutEdge G,∑ k∈offShortFreshKeptDepths (offShortReleaseCutoff L N) B a b,
      ((offShortFreshActualFixedRootKeys N d k a b L B G base shared e).card:ℝ)*
        degreeGateForkMass h a b (k+1) 1
  refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N)
    (offShortReleaseGood N) _ (fun G=>(K*q)*mass G) 0 i (physicalCompleteGraph N) ?_).trans ?_
  · intro G hg
    unfold mass
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    unfold offShortFreshActualRootRow offShortFreshActualRestoredRoot
    rw [←Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro k hk
    have hkJ : k+1+a+b≤offShortReleaseCutoff L N := (Finset.mem_filter.mp hk).2.2
    refine (hD d hd G (by simpa using hg) dial hDial B a b k base shared e hkJ).trans_eq ?_
    dsimp only [K,q,h]
    ring
  · rw [guardedHostMean_mul]
    exact mul_le_mul_of_nonneg_left (hMass i hi d B base shared (by omega)) (mul_nonneg hK hq)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
