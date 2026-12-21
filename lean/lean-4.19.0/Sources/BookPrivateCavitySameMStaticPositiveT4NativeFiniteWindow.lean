module

public import BookPrivateCavitySameMStaticObservedNativeTV
public import BookPrivateCavitySameMStaticPositiveT4NativePatternL2
public import BookPrivateCavitySameMStaticPositiveT4NativeCycle
public import BookPrivateCavitySameMStaticPositiveT4NativeDensity
public import BookPrivateCavitySameMStaticPositiveT4FarWindow
public import BookPrivateCavitySameMStaticPositiveT4TraceCarrier
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Filter Reservoir
open scoped BigOperators Topology
set_option maxHeartbeats 800000 in
theorem staticFinite_centered_bounded_interval_limits
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (k : ℕ→ℕ) (P : ∀ i,StaticParityGraphType (W i) (k i)→ℝ)
    (hP : ∀ i G,0≤P i G) (hMass : ∀ i, ∑ G,P i G=1)
    (kept : ∀ i,StaticParityGraphType (W i) (k i)→Bool)
    (hKeep : ∀ i G,kept i G=true→StaticGlobalMainGate G)
    (hInf : Tendsto (fun i=>(Fintype.card (W i):ℝ)) atTop atTop)
    (N : ℕ→ℝ) (hN : ∀ᶠ i in atTop,0<N i)
    (b : ℝ) (hb : 0≤b) (L : ℕ) (hL : 2≤L)
    (hDensity : Tendsto (fun i=>finiteWeightedMean (P i) (fun G=>(scaledObservedDensity G-b)^2)) atTop (𝓝 0))
    (hPath : ∀ j,0<j→j≤L→Tendsto (fun i=>finiteWeightedMean (P i)
      (fun G=>((Fintype.card (staticLabelledAlternatingPath G.1 j):ℝ)/N i-b^(2*j+1))^2)) atTop (𝓝 0))
    (hFresh : ∀ j,2≤j→j≤L→Tendsto (fun i=>finiteWeightedMean (P i)
      (fun G=>((Fintype.card (staticLabelledAlternatingFreshChord G.1 j):ℝ)/N i-b^(2*j+3))^2)) atTop (𝓝 0))
    (hStale : ∀ j∈Finset.Icc 3 L,Tendsto (fun i=>staticCommonGatedMoment (P i) (kept i)
      (fun G=>physicalStaleChordCount G.1 j)/N i) atTop (𝓝 0)) :
    Tendsto (fun i=>staticCommonGatedMoment (P i) (kept i)
      (fun G=>|lengthTwoFreshCentered G.1 (physicalColorCenter G.1)|)/(N i)) atTop (𝓝 0) ∧
    Tendsto (fun i=>staticCommonGatedMoment (P i) (kept i)
      (fun G=>|longFinitePathCentered G.1 (physicalColorCenter G.1) L|)/(N i)) atTop (𝓝 0) := by
  classical
  have hNcard := hInf.eventually_ge_atTop (4:ℝ)
  have hCenter : Tendsto (fun i=>staticCommonGatedMoment (P i) (kept i)
      (fun G=>|physicalColorCenter G.1-b^2|)) atTop (𝓝 0) := by
    have hh := ((hDensity.sqrt).const_mul (2+b)).add (hInf.const_div_atTop 8)
    simp only [Real.sqrt_zero,mul_zero,add_zero] at hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · filter_upwards with i
      exact normalized_gatedMoment_nonneg (P i) (hP i) (kept i) _ (fun _=>abs_nonneg _)
    · filter_upwards [hNcard] with i hi
      exact staticCommon_center_true_density_L2 (P i) (hP i) (hMass i) (kept i) (hKeep i) hi b hb
  have hB (j : ℕ) (hj : 2≤j) (hjL : j≤L) :
      Tendsto (fun i=>finitePositiveCancellationBound (P i) (kept i) j (N i) b) atTop (𝓝 0) := by
    have hh := (((hFresh j hj hjL).sqrt.const_mul (2:ℝ)).add ((hPath j (by omega) hjL).sqrt.const_mul (2:ℝ))).add
      (hCenter.const_mul (|2*b^(2*j+1)|))
    simpa only [finitePositiveCancellationBound,Real.sqrt_zero,mul_zero,add_zero] using hh
  have hBool : ∀ i, 4≤(Fintype.card (W i):ℝ)→∀ G,kept i G=true→|physicalColorCenter G.1|≤1 := by
    intro i hi G hG
    exact physicalColorCenter_le_one_of_global G (hKeep i G hG)
      (by exact_mod_cast (show (2:ℝ)≤Fintype.card (W i) by linarith))
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hB 2 (by decide) hL)
    · filter_upwards [hN] with i hi
      exact div_nonneg (normalized_gatedMoment_nonneg (P i) (hP i) (kept i) _ (fun _=>abs_nonneg _)) hi.le
    · filter_upwards [hN,hNcard] with i hi hj
      have h := staticCommon_positiveCentered_budget (P i) (hP i) (hMass i) (kept i) 2
        (by decide) (N i) b (hBool i hj)
      simp only [←lengthTwoFreshCentered_exact,abs_div,abs_of_pos hi] at h
      simpa only [finitePositiveCancellationBound,div_eq_inv_mul,staticCommonGatedMoment_mul] using h
  · let R := Finset.Icc 3 L
    have h₁ : Tendsto (fun i=>∑ j∈R,finitePositiveCancellationBound (P i) (kept i) j (N i) b) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finset_sum R (fun j hj=>hB j (by
        have := (Finset.mem_Icc.mp hj).1
        omega) (Finset.mem_Icc.mp hj).2)
    have h₂ : Tendsto (fun i=>∑ j∈R,staticCommonGatedMoment (P i) (kept i)
        (fun G=>physicalStaleChordCount G.1 j)/N i) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finset_sum R hStale
    have hh := h₁.add h₂
    rw [add_zero] at hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · filter_upwards [hN] with i hi
      exact div_nonneg (normalized_gatedMoment_nonneg (P i) (hP i) (kept i) _ (fun _=>abs_nonneg _)) hi.le
    · filter_upwards [hN,hNcard] with i hi hj
      have h := staticCommon_longFiniteCentered_budget (P i) (hP i) (hMass i) (kept i) L (N i) b hi (hBool i hj)
      simp only [abs_div,abs_of_pos hi] at h
      simpa only [R,div_eq_inv_mul,staticCommonGatedMoment_mul] using h

section
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def t4ActualSixKeep {k : ℕ} (L : ℕ) (G : StaticParityGraphType V k) : Bool :=
  actualStaticFullKeep L G && !t4ActualTraceSixBad G

theorem t4ActualSixKeep_spec {k : ℕ} (L : ℕ) (G : StaticParityGraphType V k)
    (h : t4ActualSixKeep L G=true) :
    actualStaticFullKeep L G=true ∧
    ((Matrix.trace (frozenAdjMatrix (fullNeighbors G.1)^6):ℕ):ℝ)≤
      2*(staticGlobalDegreeCap (Fintype.card V):ℝ)^6 := by
  have hG := Bool.and_eq_true_iff.mp h
  exact ⟨hG.1,by simpa [t4ActualTraceSixBad] using hG.2⟩

theorem t4ActualSixKeep_loss {k : ℕ} (L : ℕ)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) :
    weightedTest (staticCommonMass P) (fun G=> !t4ActualSixKeep L G) ≤
      weightedTest (staticCommonMass P) (fun G=> !actualStaticFullKeep L G) +
      weightedTest P t4ActualTraceSixBad := by
  classical
  unfold weightedTest
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro G _
  let c := staticCommonMass P G
  let p := P G
  let g := actualStaticFullKeep L G
  let b := t4ActualTraceSixBad G
  have hc : 0≤c := le_min (hP G) (uniformMatchingSection_nonneg staticGraphEdgeCount P hP _)
  have hcp : c≤p := min_le_left _ _
  have hp : 0≤p := hP G
  change (if !(g && !b) then c else 0)≤(if !g then c else 0)+(if b then p else 0)
  cases g <;> cases b <;> simp <;> linarith
end

theorem actual_static_six_keep_tends_zero
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (hMain : Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i))
      (fun G=> !staticGlobalMainGateB G)) atTop (𝓝 0))
    (L : ℕ) (hK : ((2*L+2:ℕ)+55:ℝ)*JSP960.BookJointSurvival.Timeline.sharedCutEta<1/2) :
    Tendsto (fun i=>weightedTest (staticCommonMass (actualPhysicalStaticMass (W i)))
      (fun G=> !t4ActualSixKeep L G)) atTop (𝓝 0) := by
  classical
  let P (i : ℕ) := actualPhysicalStaticMass (W i)
  let hP (i : ℕ) := actualPhysicalStaticMass_nonneg (W i)
  have hInf' : Tendsto (fun i=>(Fintype.card (W i):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hInf
  have h61 := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<61)).comp hInf').const_mul
    (4*(4*(200*Real.exp 4)*(13/10)))
  have h1 := hInf'.const_div_atTop (4*(200*Real.exp 4)*forestMomentConst 384)
  have h32 := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/2)).comp hInf').const_mul
    (16*(200*Real.exp 4)*singleSeedMomentConst 128)
  have h16 := (((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).comp hInf').const_div_atTop 2).const_mul
    ((Finset.Icc 3 (2*L+2)).card:ℝ)
  have hCode := actualPhysicalStaticMass_codegree_gate hInf L
  have hSpec := actual_static_trace_six_gate hInf
  have hh := (((((hMain.add h61).add h1).add h32).add hCode).add h16).add hSpec
  simp only [mul_zero,add_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards with i
    exact Finset.sum_nonneg (fun G _=>by
      split
      · exact le_min (hP i G) (uniformMatchingSection_nonneg staticGraphEdgeCount _ (hP i) _)
      · exact le_rfl)
  · have hCy := t4_actual_carrier_cycles_fixed_cap hInf (2*L+2) hK
    filter_upwards [fullKeep_loss_eventually hInf' P hP (fun i=>(actualPhysicalStaticMass_total _).le)
      L 2 (by norm_num) hCy] with i hi
    simpa only [neg_div] using (t4ActualSixKeep_loss L (P i) (hP i)).trans (add_le_add_right hi _)

end JSP960.BookPrivateCavity.SameM
