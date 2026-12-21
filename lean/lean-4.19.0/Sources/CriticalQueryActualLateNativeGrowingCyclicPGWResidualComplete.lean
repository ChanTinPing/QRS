module

public import CriticalQueryActualLateNativeGrowingCyclicPGWTrueComplete
public import CriticalQueryActualLateNativeGrowingCyclicOnlyDebt0795
@[expose] public section

/-! Both forests and the labelled cyclic marginal are now comparison
theorems, not stopped-hole hypotheses. The true terminal energy remains
the common geometric input. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable FIFO Poissonization Reference
open JSP960.TerminalDegreeAdaptive
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 6300000 in
theorem native_0795_stopped_residual_labelled_tv_raw_roster (ε : ℝ) (hε : 0<ε) :
    ∃ η>0, ∃ e>0, ∀ᶠ n : ℕ in atTop,∀ (z : OriginalRank n) (r : ℕ),
    let R := √(n:ℝ)
    let a := (159/200:ℝ)
    let G := terminalSampleHost n z

    let T := nativeDensityTunedHorizon n a
    let q := nativeActualTerminalQ n z
    (R≤(r:ℝ) ∧ (r:ℝ)≤2*R ∧ r≤n ∧
      |(r:ℝ)*nativeActualTerminalQ n z-1|≤R^(-1/3+nativeCriticalEnergyTolerance a)) →
    nativeRMSHostBad n η z=false → nativeRMSHostBad n e z=false →
    nativeRMSHostBad n 1 z=false → terminalHostP3Bad n e z=false → nativeCyclicTraceBad n z=false →
    nativeActualTerminalEnergy n z≤R^(3+nativeCriticalEnergyTolerance a/4) →
    ∀ (hr : r≤(univ : Finset (Fin n)).card) (d : Fin n) (hq : 0<q) (h1 : q<1),
      nativeActualStopHoleTV G (initCanonical univ r hr) n (nativeLateStart T) T d q hq h1≤ε := by
  obtain ⟨η,hη,e,he,hCyc⟩ := native_0795_actual_stopped_cyclic_marginals_raw_roster (ε/2) (by positivity)
  refine ⟨η,hη,e,he,?_⟩
  filter_upwards [hCyc,native_0795_stopped_hole_tv_only_cyclic_debt_raw_roster (ε/2) (by positivity)] with n hCyc hForest
  intro z r R a G T q hRaw hηG heG h1G hP3 hTrace hEnergy hr d hq h1
  let I := initCanonical (univ : Finset (Fin n)) r hr
  let J := nativeLateStart T
  let C := fun (j : ℕ) (w : Path (IntegerAction n×OrderedArrival n (Fin n)) j)=>
    let F := orderedForwardCursor G n j I w
    let P := nativeHostHoleLabelledLaw G F.state.unseen F.quota F.valid d
    let Q := nativeERResidualLabelledLaw F.quota q hq h1
    let key := nativeLabelledCycleKey F.quota (nativeResidualCoreLengths0795 n)
    halfMassL1 (mapLaw P key) (mapLaw Q key)
  have hF : nativeActualStopHoleTV G I n J T d q hq h1≤
      nativeStoppedWeightedCost G I n J T C+ε/2 := hForest z r hRaw h1G hEnergy hr d hq h1
  have hCV : nativeStoppedWeightedCost G I n J T C≤ε/2 := by
    refine (native_stopped_weighted_cost_mono_on_pos G I n J T C (fun _ _=>ε/2) ?_).trans
      (native_stopped_weighted_cost_constant G I n J T (ε/2) (by positivity))
    intro j hj w hw hs
    exact halfMassL1_le_of_EventTV _ _ _ (hCyc z r hRaw hηG heG hP3 hTrace hEnergy hq h1 j hr hj w hw hs d)
  exact hF.trans (by linarith only [hCV])

#print axioms native_0795_stopped_residual_labelled_tv_raw_roster
end
end JSP960.CriticalQuery.FixedSample


