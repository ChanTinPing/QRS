module

public import TrueFourCycleThinOriginalCellGrid
public import TrueFourCycleIndependentOffNativeMinimalDisjointJointPayment
public import TrueFourCycleIndependentOffNativeMultipleRepeatDisjointShortEmpty
public import TrueFourCycleIndependentOffNativeMultipleRepeatEqualHarmonic
public import TrueFourCycleIndependentOffNativeSharedUnequalActualTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology Interval
noncomputable section

def offThinOriginalCellAtomMass (N d lo J : ℕ) (G : Graph) (b : ℝ)
    (A : ℕ→ℕ→ℕ→Finset DegreeGateHostMarkedObject) : ℝ :=
  ∑ u∈Icc lo J,∑ k∈range (u+1),∑ a∈range (u-k+1),
    ∑ z∈A u k a,|degreeGateNativeMarkedCoefficient N d G 1 b z|

private theorem off_thin_original_atom_mass_mono
    (N d lo J J' : ℕ) (G : Graph) (b : ℝ) (hJ : J≤J')
    (A B : ℕ→ℕ→ℕ→Finset DegreeGateHostMarkedObject)
    (hAB : ∀ u∈Icc lo J,∀ k≤u,∀ a≤u-k,A u k a⊆B u k a) :
    offThinOriginalCellAtomMass N d lo J G b A≤offThinOriginalCellAtomMass N d lo J' G b B := by
  refine (show offThinOriginalCellAtomMass N d lo J G b A ≤ offThinOriginalCellAtomMass N d lo J G b B from ?_).trans ?_
  · unfold offThinOriginalCellAtomMass
    refine sum_le_sum (fun u hu=>sum_le_sum (fun k hk=>sum_le_sum (fun a ha=>?_)))
    exact sum_le_sum_of_subset_of_nonneg (hAB u hu k (Nat.le_of_lt_succ (mem_range.mp hk))
      a (Nat.le_of_lt_succ (mem_range.mp ha))) (fun _ _ _=>abs_nonneg _)
  · unfold offThinOriginalCellAtomMass
    exact sum_le_sum_of_subset_of_nonneg
      (fun u hu=>mem_Icc.mpr ⟨(mem_Icc.mp hu).1,(mem_Icc.mp hu).2.trans hJ⟩)
      (fun _ _ _=>sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>abs_nonneg _))))

private theorem off_thin_original_atoms_control_dial
    (N d lo J : ℕ) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N))
    (base : Offer) (P : DegreeGateHostMarkedObject→Prop) (b c m : ℝ)
    (hc : 0≤c) (hm : 0 < m)
    (hLive : m≤((liveProposals (physicalCompleteOffers N) G).card:ℝ))
    (hGrad : ∀ e∈G.toFinset,|offShortReleaseActualGradient N base G e|≤c) :
    let A := (offThinOriginalBank N d G).filter (fun z=>P z ∧
      lo≤degreeGateNativePositiveCount N d G z ∧ degreeGateNativePositiveCount N d G z≤J)
    |offNativeRetainedDialScore N d G A (offShortReleaseActualGradient N base G) b|≤
      (2*c/m)*offThinOriginalCellAtomMass N d lo J G b (fun u k a=>offThinOriginalCell N d u k a G P) := by
  intro A
  have hRoot (z : DegreeGateHostMarkedObject) (hz : z∈A) : z.1∈G.toFinset :=
    ((off_thin_original_bank_mem N d G z).mp (mem_filter.mp hz).1).1
  refine (off_short_native_signed_row_gradient N d G A G.toFinset
    (offShortReleaseActualGradient N base G) b c m hc hm hLive hRoot hGrad).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ e∈G.toFinset,∑ z∈A.filter (fun z=>z.1=e),
        |degreeGateNativeMarkedCoefficient N d G 1 b z| :=
      sum_le_sum fun _ _=>abs_sum_le_sum_abs _ _
    _ = ∑ z∈A,|degreeGateNativeMarkedCoefficient N d G 1 b z| :=
      Finset.sum_fiberwise_of_maps_to (g:=fun z : DegreeGateHostMarkedObject=>z.1) hRoot _
    _ = _ := off_thin_original_cell_grid_sum N d J lo G hG P
      (fun z=>|degreeGateNativeMarkedCoefficient N d G 1 b z|)

/-- A stopped atom estimate for an ordered native owner pays the
matching restriction of the original derivative on the joint guard. -/
theorem off_thin_original_retained_cells_annealed
    (r L lo : ℕ) (base : Offer)
    (P : ℕ→ℕ→Graph→DegreeGateHostMarkedObject→Prop)
    (Owner : ℕ→ℕ→Graph→ℕ→ℕ→ℕ→Finset DegreeGateHostMarkedObject)
    (Width : ℕ→ℕ→ℝ)
    (hOwner : ∀ N d G, G.Sublist (physicalCompleteGraph N) →
      ∀ u∈Icc lo (longInjectiveMiddleLogCut N 10),∀ k≤u,∀ a≤u-k,
        offThinOriginalCell N d u k a G (P N d G)⊆Owner N d G u k a)
    (hMom : ∀ᶠ N : ℕ in atTop,∀ i∈ordinaryThinBand N,∃ D : ℕ,
      ∀ d≥D,∀ b∈Set.Icc (0:ℝ) 1,
      guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
        (fun G=>offThinOriginalCellAtomMass N d lo (offShortReleaseCutoff L N) G b (Owner N d G))
        i 0 (physicalCompleteGraph N)≤Width N i) :
    ∀ᶠ N : ℕ in atTop,∀ i∈ordinaryThinBand N,∃ D : ℕ,∀ d≥D,
      ordinaryJointThinChargeMean r N i (fun G=>
        |offThinNativeSignedSector N d G base (fun z=>decide (P N d G z ∧
          lo≤degreeGateNativePositiveCount N d G z ∧
          degreeGateNativePositiveCount N d G z≤longInjectiveMiddleLogCut N 10)) true|)
        ≤ (2*offShortReleaseGradientBound N i/offShortReleaseLiveFloor N i)*Width N i := by
  filter_upwards [hMom,off_native_minimal_disjoint_common_cut_le_owner L,off_short_release_actual_gradient_bound,
    off_short_release_deep_guard_live_lower,off_short_release_actual_harmonic_grid,
    eventually_ge_atTop (12:ℕ)] with N hMom hCut hGrad hLive hGrid hN
  intro i hi
  obtain ⟨D,hD⟩ := hMom i hi
  refine ⟨D,?_⟩
  intro d hd
  let J := longInjectiveMiddleLogCut N 10
  let A (G : Graph) := (offThinOriginalBank N d G).filter (fun z=>P N d G z ∧
    lo≤degreeGateNativePositiveCount N d G z ∧ degreeGateNativePositiveCount N d G z≤J)
  let T := physicalCompleteOffers N
  let G₀ := physicalCompleteGraph N
  let Q := offLongRootJointGuard r N
  let Q₀ := offShortReleaseGood N
  let C := offShortReleaseGradientBound N i
  let M := offShortReleaseLiveFloor N i
  let W (G : Graph) (b : ℝ) :=
    offThinOriginalCellAtomMass N d lo (offShortReleaseCutoff L N) G b (Owner N d G)
  let F (G : Graph) (b : ℝ) :=
    offNativeRetainedDialScore N d G (A G) (offShortReleaseActualGradient N base G) b
  have hiH := (mem_Ico.mp hi).2.le
  have hc : 0≤C := by unfold C offShortReleaseGradientBound bflSignedWeight; positivity
  have hm : 0<M := by
    have hiR : (i:ℝ)≤lowerCommonSteps N := by exact_mod_cast hiH
    have hL : 0<lowerCommonM₀ N-3*(i:ℝ) := by linarith only [hiR,hGrid.1]
    have hiCut : i≤actualCut offDeepEta N := by
      have hEta : sharedCutEta=offDeepEta := by norm_num [sharedCutEta,offDeepEta]
      rw [←hEta]
      exact hiH
    have hWheel := wheel_integerCut_corridor hN (show 0≤offDeepEta by norm_num [offDeepEta])
      (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hiCut
    have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hh := (Real.rpow_pos_of_pos hN0 _).trans_le hWheel.2.2.1
    change 0<(lowerCommonM₀ N-3*(i:ℝ))*wheelCutDensity N (lowerCommonM₀ N) i/6
    exact div_pos (mul_pos hL hh) (by norm_num)
  have hCont (G : Graph) : Continuous (F G) := by
    simpa only [F,offNativeRetainedDialScore,mul_div_assoc] using!
      ((continuous_const : Continuous (fun _ : ℝ => (2:ℝ))).mul
        (off_native_retained_signed_dial_continuous N d G (A G)
          (offShortReleaseActualGradient N base G) 1))
  have hPoint (b : ℝ) (hb : b∈Set.Icc (0:ℝ) 1) :
      guardedHostMean T Q (fun G=>|F G b|) i 0 G₀≤(2*C/M)*Width N i := by
    have hHost (G : Graph) (hg' : Q (0+i) G) : |F G b|≤(2*C/M)*W G b := by
      have hg : Q i G := by simpa only [zero_add] using hg'
      have hG : G.Sublist (physicalCompleteGraph N) := hg.1.2.2
      refine (off_thin_original_atoms_control_dial N d lo J G hG base (P N d G) b C M hc hm
        (hLive i G hg.1.1) (fun e _=>hGrad i G hg.1.1 base e)).trans ?_
      exact mul_le_mul_of_nonneg_left
        (off_thin_original_atom_mass_mono N d lo J (offShortReleaseCutoff L N) G b hCut _ _
          (hOwner N d G hG)) (by positivity)
    refine (degree_gate_guarded_mean_mono_terminal T Q _ _ i 0 G₀ hHost).trans ?_
    rw [guardedHostMean_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (off_native_fixed_shape_guard_restrict T Q Q₀ (fun G=>W G b) ?_
      (fun _ _ h=>h.1) i 0 G₀).trans (hD d hd b hb)
    intro G
    unfold W offThinOriginalCellAtomMass
    exact sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>abs_nonneg _))))
  change guardedHostMean T Q _ i 0 G₀≤_
  have hScore (G : Graph) := off_thin_original_cell_bank_score N d G base
    (fun z=>P N d G z ∧ lo≤degreeGateNativePositiveCount N d G z ∧ degreeGateNativePositiveCount N d G z≤J)
  refine le_trans ?_ (off_native_guarded_integrated_cost_bound T Q F hCont i 0 G₀ _ hPoint)
  apply le_of_eq
  apply congrArg (fun f : Graph→ℝ=>guardedHostMean T Q f i 0 G₀)
  funext G
  exact congrArg abs (hScore G)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
