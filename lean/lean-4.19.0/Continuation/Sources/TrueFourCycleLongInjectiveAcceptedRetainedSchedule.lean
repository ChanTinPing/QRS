module

public import TrueFourCycleLongInjectiveActualSelectedRootRoster
public import TrueFourCycleLongInjectiveActualUnequalGainEndpoint
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical ENNReal BigOperators Topology Interval
noncomputable section

def longInjectiveAcceptedRetainedGuard (a : ℝ) (N i : ℕ) (G : Graph) : Prop :=
  G.Sublist (physicalCompleteGraph N) ∧ t4ActualGood N a i G ∧
  sharedBFLBeforeStrips N canonicalBFLM longInjectiveGamma i G ∧
  ¬longInjectiveDegreeBad N ⟨G,i,fun _=>0,fun _=>0⟩

def longInjectiveAcceptedRetainedRootAllDials
    (N i d B L : ℕ) (G : Graph) : Prop :=
  ∀ (base : Offer) (e : CutEdge G) (b : ℝ),b∈Icc (0:ℝ) 1→
    let J := longInjectiveMiddleLogCut N 10
    let A := longInjectiveActualSelectedRootRoster N d B L J G base
    |∑ w∈A.filter (fun w=>w.1=e.val),degreeGateNativeMarkedCoefficient N d G 1 b w|≤
      (N:ℝ)^(-1/2+longInjectiveGradGain/2)*Real.sqrt (sharedBFLD N i)

/-- Take the maximum over the finite roster of actual physical
subgraphs before observing the accepted prefix. The depth can always
be enlarged again to pay the independent middle or deep schedule. -/
theorem longInjective_actual_retained_schedule
    {a v : ℝ} (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hV : 5*v<longInjectiveGamma)
    (hVG : longInjectiveSlack+4*v<3*longInjectiveGradGain/8)
    (hVS : v≤longInjectiveGradGain/32)
    (B : ℕ) :
    ∃ L₀ : ℕ,∀ L≥L₀,∃ D : ℕ→ℕ→ℕ,∀ᶠ N : ℕ in atTop,∀ i : ℕ,∀ G : Graph,
      longInjectiveAcceptedRetainedGuard a N i G→
      ∀ d≥D N i,longInjectiveAcceptedRetainedRootAllDials N i d B L G := by
  classical
  obtain ⟨qMix,hRow⟩ := eventually_longInjective_actual_retained_row ha haε hv hV hVG hVS
  refine ⟨2*(qMix+1),?_⟩
  intro L hL
  have hLocal : ∀ᶠ N : ℕ in atTop, ∀ i : ℕ,∀ G : Graph,
      longInjectiveAcceptedRetainedGuard a N i G→
      ∃ D : ℕ,∀ d≥D,longInjectiveAcceptedRetainedRootAllDials N i d B L G := by
    filter_upwards [hRow B L hL,eventually_ge_atTop (12:ℕ)] with N hRow hn
    intro i G hG
    let z : TrackingState := ⟨G,i,fun _=>0,fun _=>0⟩
    let J := longInjectiveMiddleLogCut N 10
    have hOld := hG.2.1
    have hSharp := hG.2.2.1
    obtain ⟨hLJ,q,hr⟩ := hRow i G hOld hSharp hG.1 hG.2.2.2
    obtain ⟨_,hz,_⟩ := (sharedBFLBeforeStrips_iff N canonicalBFLM longInjectiveGamma z).mp hSharp
    have hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset :=
      fun e he=>List.mem_toFinset.mpr (hG.1.subset (List.mem_toFinset.mp he))
    have hSort (f : CutEdge G) : f.val.1≤f.val.2 :=
      (hz.2.2 f.val (List.mem_toFinset.mp f.property)).1.le
    refine ⟨q+J+1,?_⟩
    intro d hd base e b hb
    let dial : ℝ≥0∞ := ENNReal.ofReal b
    let : Fact (dial≤1) := ⟨by simpa [dial] using ENNReal.ofReal_le_ofReal hb.2⟩
    have hBReal : dial.toReal=b := ENNReal.toReal_ofReal hb.1
    have H := hr d hd base e hSort dial
    rw [hBReal] at H
    dsimp only
    rw [longInjective_actual_selected_root_sum N d B L J G base e hComp hSort hLJ]
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at H
    exact (le_mul_of_one_le_left (abs_nonneg _) (by norm_num : (1:ℝ)≤2)).trans H
  let V (N : ℕ) := (physicalCompleteGraph N).sublists.toFinset
  let q0 (N i : ℕ) (G : Graph) :=
    if P : ∃ d₀,∀ d≥d₀,longInjectiveAcceptedRetainedRootAllDials N i d B L G then P.choose else 0
  let q (N i : ℕ) := (V N).sup (q0 N i)
  refine ⟨q,?_⟩
  filter_upwards [hLocal] with N hN
  intro i G hG d hd
  have hV : G∈V N := List.mem_toFinset.mpr (List.mem_sublists.mpr hG.1)
  have hq : q0 N i G≤d := (Finset.le_sup hV).trans hd
  have H := hN i G hG
  unfold q0 at hq
  rw [dite_eq_left H] at hq
  exact H.choose_spec d hq
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
