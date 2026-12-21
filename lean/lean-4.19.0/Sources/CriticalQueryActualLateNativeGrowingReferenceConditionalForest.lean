module

public import CriticalQueryActualLateNativeGrowingLongCoreReference
public import CriticalQueryActualLateNativeReferenceCyclicDebt
@[expose] public section

/-! There is no separate static forest-density gate: after conditioning
on the literal cyclic key, the reference debt is superpolynomial from
its own same-density subcritical residual long-cycle tail. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Real FIFO Predictable Poissonization Reference JSP960.BookJointSurvival.Timeline
open JSP960.TerminalDegreeAdaptive JSP960.CodegreeMomentAssembly
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 3100000 in
theorem native_0795_reference_conditional_forest_cost_raw_roster
    (ε : ℝ) (hε : 0<ε) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ (z : OriginalRank n) (r : ℕ),
    let R := √(n:ℝ)
    let a := (159/200:ℝ)
    let G := terminalSampleHost n z

    let T := nativeDensityTunedHorizon n a
    let q := nativeActualTerminalQ n z
    (R≤(r:ℝ) ∧ (r:ℝ)≤2*R ∧ r≤n ∧
      |(r:ℝ)*nativeActualTerminalQ n z-1|≤R^(-1/3+nativeCriticalEnergyTolerance a)) →
    terminalHostDegreeBad n z=false → nativeFIFOSpectralBad n z=false →
    nativeActualTerminalEnergy n z≤R^(3+nativeCriticalEnergyTolerance a/4) →
    ∀ (j : ℕ) (hr : r≤(univ : Finset (Fin n)).card), j≤T →
    ∀ w : Path (IntegerAction n×OrderedArrival n (Fin n)) j,
      0<(orderedTrueTape G n j (initCanonical univ r hr)).mass w →
      firstLateEmpty (nativeLateStart T) j (mapPath Prod.fst j w)=some j →
      let F := orderedForwardCursor G n j (initCanonical univ r hr) w
      ∀ (hq : 0<q) (h1 : q<1),
      let Q := nativeERResidualLabelledLaw F.quota q hq h1
      let key := nativeLabelledCycleKey F.quota (nativeResidualCoreLengths0795 n)
      nativeCycleConditionalTV F.quota Q key (fun C=>nativeAcyclicERForestLaw F.quota C q hq h1)≤R^(-c) := by
  filter_upwards [native_0795_reference_forest_gate_long_core_raw_roster ε hε c] with n h
  intro z r
  dsimp only
  intro hRaw hG hSpec hU j hr hj w hw hStop hq h1
  let G := terminalSampleHost n z
  let q := nativeActualTerminalQ n z

  let F := orderedForwardCursor G n j (initCanonical univ r hr) w
  refine (native_reference_cyclic_forest_average_debt F.quota (nativeResidualCoreLengths0795 n)
    q hq h1).trans ?_
  exact h z r hRaw hG hSpec hU j hr hj w hw hStop hq h1

#print axioms native_0795_reference_conditional_forest_cost_raw_roster
end
end JSP960.CriticalQuery.FixedSample


