module

public import CriticalQueryActualLateNativeGrowingReferenceConditionalForest
public import CriticalQueryTrueResidualForestActualGrowingCyclicFinish
@[expose] public section

/-! Conditional on the same production host-energy gate, late labelled
adjacency TV is controlled solely by the cyclic marginal, plus a
uniformly vanishing forest error. Neither forest law is left as a
probability hypothesis. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Real FIFO Predictable Poissonization Reference JSP960.BookJointSurvival.Timeline
open JSP960.TerminalDegreeAdaptive JSP960.CodegreeMomentAssembly
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 2500000 in
theorem native_0795_stopped_hole_tv_only_cyclic_debt_raw_roster (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (z : OriginalRank n) (r : ℕ),
    let R := √(n:ℝ)
    let a := (159/200:ℝ)
    let G := terminalSampleHost n z

    let T := nativeDensityTunedHorizon n a
    let q := nativeActualTerminalQ n z
    (R≤(r:ℝ) ∧ (r:ℝ)≤2*R ∧ r≤n ∧
      |(r:ℝ)*nativeActualTerminalQ n z-1|≤R^(-1/3+nativeCriticalEnergyTolerance a)) →
    nativeRMSHostBad n 1 z=false →
    nativeActualTerminalEnergy n z≤R^(3+nativeCriticalEnergyTolerance a/4) →
    ∀ (hr : r≤(univ : Finset (Fin n)).card) (d : Fin n) (hq : 0<q) (h1 : q<1),
      let I := initCanonical univ r hr
      let J := nativeLateStart T
      let cyc := fun (j : ℕ) (w : Path (IntegerAction n×OrderedArrival n (Fin n)) j)=>
        let F := orderedForwardCursor G n j I w
        let P := nativeHostHoleLabelledLaw G F.state.unseen F.quota F.valid d
        let Q := nativeERResidualLabelledLaw F.quota q hq h1
        let key := nativeLabelledCycleKey F.quota (nativeResidualCoreLengths0795 n)
        halfMassL1 (mapLaw P key) (mapLaw Q key)
      nativeActualStopHoleTV G I n J T d q hq h1≤
        nativeStoppedWeightedCost G I n J T cyc+ε := by
  have hR := (native_sqrt_negative_power_tendsto (-1) (by norm_num)).eventually
    (eventually_le_nhds (show (0:ℝ)<ε/2 by positivity))
  filter_upwards [native_0795_true_cyclic_forest_debt_eventually_raw_roster (ε/2) (by positivity),
    native_0795_reference_conditional_forest_cost_raw_roster 1 (by norm_num) 1,hR] with n hActual hRef hSmall
  intro z r
  dsimp only
  intro hRaw hHost hU hr d hq h1
  let I := initCanonical (univ : Finset (Fin n)) r hr
  let J := nativeLateStart (nativeDensityTunedHorizon n (159/200))
  let cyc := fun (j : ℕ) (w : Path (IntegerAction n×OrderedArrival n (Fin n)) j)=>
    let F := orderedForwardCursor (terminalSampleHost n z) n j I w
    let P := nativeHostHoleLabelledLaw (terminalSampleHost n z) F.state.unseen F.quota F.valid d
    let Q := nativeERResidualLabelledLaw F.quota (nativeActualTerminalQ n z) hq h1
    let key := nativeLabelledCycleKey F.quota (nativeResidualCoreLengths0795 n)
    halfMassL1 (mapLaw P key) (mapLaw Q key)
  let R := √(n:ℝ)
  let G := terminalSampleHost n z
  let T := nativeDensityTunedHorizon n (159/200)
  let q := nativeActualTerminalQ n z
  let cost := fun (j : ℕ) (w : Path (IntegerAction n×OrderedArrival n (Fin n)) j)=>
    let F := orderedForwardCursor G n j I w
    let P := nativeHostHoleLabelledLaw G F.state.unseen F.quota F.valid d
    let key := nativeLabelledCycleKey F.quota (nativeResidualCoreLengths0795 n)
    nativeCycleConditionalTV F.quota P key (fun C=>nativeAcyclicERForestLaw F.quota C q hq h1)
  have hGate := (Bool.or_eq_false_iff.mp hHost).1
  obtain ⟨hDegree,hSpectral,_⟩ := native_fifo_host_gate_extract z hGate
  have hAct := hActual z r hRaw hHost hU hr d hq h1
  change nativeStoppedWeightedCost G I n J T cost≤ε/2 at hAct
  have h := native_stopped_hole_debt_through_forest_reference G I n J T d q hq h1
    (fun _ _=>nativeResidualCoreLengths0795 n) cyc cost (fun _ _=>R^(-1:ℝ)) ?_
  · rw [native_stopped_weighted_cost_add,native_stopped_weighted_cost_add] at h
    have hB := native_stopped_weighted_cost_constant G I n J T (R^(-1:ℝ)) (by positivity)
    exact h.trans (by linarith only [hAct,hB,hSmall])
  · intro j hj w hw hS
    dsimp only
    refine ⟨le_rfl,fun C=>nativeAcyclicERForestLaw _ C q hq h1,le_rfl,?_⟩
    exact hRef z r hRaw hDegree hSpectral hU j hr hj w hw hS hq h1

#print axioms native_0795_stopped_hole_tv_only_cyclic_debt_raw_roster
end
end JSP960.CriticalQuery.FixedSample


