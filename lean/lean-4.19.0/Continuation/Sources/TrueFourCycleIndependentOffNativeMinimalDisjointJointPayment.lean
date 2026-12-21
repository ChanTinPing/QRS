module

public import TrueFourCycleIndependentOffNativeMinimalDisjointPartition
public import TrueFourCycleIndependentOffNativeMinimalDisjointOrdinaryHarmonic
public import TrueFourCycleIndependentOffNativeMinimalDisjointTwoExtraHarmonic
public import TrueFourCycleIndependentOffNativeTrueLongRootForkJointAcceptedGuard
public import TrueFourCycleIndependentOffShortGuardedDialFubini
public import TrueFourCycleLongInjectiveActualMiddleStep
@[expose] public section

/-! Source only. Retain the owner prices on the same joint accepted
guard, with arbitrary common depth and the original smaller roster. -/
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set Real MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.IntegerCut JSP960.CodegreeMomentAssembly JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology Interval
noncomputable section

def offNativeMinimalDisjointSideRoster (extra equal : Bool) (N d l r k : ℕ)
    (G : Graph) (base : Offer) : Finset DegreeGateHostMarkedObject :=
  if extra then offNativeMinimalTwoExtraActualRoster equal N d l r k G base
  else offNativeMinimalOrdinaryActualRoster equal N d l r k G base

def offNativeMinimalDisjointDialOn (N d U : ℕ) (G : Graph) (base : Offer) (b : ℝ)
    (R : Graph→ℕ→ℕ→ℕ→Finset DegreeGateHostMarkedObject) : ℝ :=
  ∑ u∈(range (U+1)).erase 0,∑ k∈range (u+1),∑ a∈range (u-k+1),
    offNativeRetainedDialScore N d G (R G u k a) (offShortReleaseActualGradient N base G) b

def offNativeMinimalDisjointSideDial (extra equal : Bool) (N d U : ℕ)
    (G : Graph) (base : Offer) (b : ℝ) : ℝ :=
  offNativeMinimalDisjointDialOn N d U G base b (fun S u k a=>
    offNativeMinimalDisjointSideRoster extra equal N d (k+a) (k+(u-k-a)) k S base)

private def offNativeMinimalDisjointAbsMassOn (N d U : ℕ) (G : Graph) (b : ℝ)
    (R : Graph→ℕ→ℕ→ℕ→Finset DegreeGateHostMarkedObject) : ℝ :=
  ∑ u∈(range (U+1)).erase 0,∑ k∈range (u+1),∑ a∈range (u-k+1),
    ∑ z∈R G u k a,|degreeGateNativeMarkedCoefficient N d G 1 b z|

private def offNativeMinimalDisjointSideAbsMass (extra equal : Bool) (N d U : ℕ)
    (G : Graph) (base : Offer) (b : ℝ) : ℝ :=
  offNativeMinimalDisjointAbsMassOn N d U G b (fun S u k a=>
    offNativeMinimalDisjointSideRoster extra equal N d (k+a) (k+(u-k-a)) k S base)

private def offNativeMinimalDisjointWidth (extra : Bool) (L N i : ℕ) : ℝ :=
  if extra then offNativeMinimalTwoExtraWidth L N i
  else 64*((offShortReleaseCutoff L N:ℝ)+2)^9*offNativeNestedLeftStoppedWidth L N i

def offNativeMinimalDisjointJointPrice (extra : Bool) (L N i : ℕ) : ℝ :=
  (2*offShortReleaseGradientBound N i/offShortReleaseLiveFloor N i) *
    (if extra then offNativeTwoExtraBandWidth L N i else offNativeMinimalDisjointWidth false L N i)

private theorem off_native_minimal_nonnegative_guard_comparison
    (T : Finset Offer) (P Q : ℕ→Graph→Prop) (hPQ : ∀ i G,P i G→Q i G)
    (f : Graph→ℝ) (hf : ∀ G,0≤f G) (k : ℕ) (G : Graph) :
    guardedHostMean T P f k 0 G≤guardedHostMean T Q f k 0 G := by
  exact off_native_fixed_shape_guard_restrict T P Q f hf hPQ k 0 G

private theorem off_native_minimal_disjoint_owner_abs_mass
    (extra equal : Bool) (L : ℕ) (base : Offer) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∃ D : ℕ,
      ∀ d≥D+offShortReleaseCutoff L N+1,∀ b∈Icc (0:ℝ) 1,
        guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
          (fun G=>offNativeMinimalDisjointSideAbsMass extra equal N d (offShortReleaseCutoff L N) G base b)
          i 0 (physicalCompleteGraph N)≤offNativeMinimalDisjointWidth extra L N i := by
  cases extra
  · exact off_native_minimal_ordinary_actual_stopped_all equal L base
  · exact off_native_minimal_two_extra_actual_stopped_all equal L base

private theorem off_native_minimal_disjoint_side_has_root
    (extra equal : Bool) (N d l r k : ℕ) (G : Graph) (base : Offer)
    (z : DegreeGateHostMarkedObject)
    (hz : z∈offNativeMinimalDisjointSideRoster extra equal N d l r k G base) :
    z.1∈G.toFinset := by
  have hA : z∈degreeGateNativeMarkedSector N d l r k G := by
    cases extra
    · exact off_native_minimal_ordinary_actual_roster_subset equal N d l r k G base hz
    · exact off_native_minimal_two_extra_actual_roster_subset equal N d l r k G base hz
  obtain ⟨e,he,hx⟩ := Finset.mem_biUnion.mp hA
  obtain ⟨_,_,hObj⟩ := Finset.mem_image.mp hx
  rw [←congrArg Prod.fst hObj]
  exact List.mem_toFinset.mpr (Finset.mem_filter.mp he).2

theorem off_native_minimal_disjoint_common_cut_le_owner (L : ℕ) :
    ∀ᶠ N : ℕ in atTop,longInjectiveMiddleLogCut N 10≤offShortReleaseCutoff L N := by
  let c := (36*Real.exp 2+10)/Real.log 2
  have hc : 0≤c := div_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  have hLog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)).eventually_ge_atTop c
  filter_upwards [hLog] with N hN
  have hK : c*Real.log (N:ℝ)≤(Real.log (N:ℝ))^2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hN (hc.trans hN)
  change ⌈c*Real.log (N:ℝ)⌉₊≤2*L+⌈(Real.log (N:ℝ))^2⌉₊
  exact (Nat.ceil_mono hK).trans (Nat.le_add_left _ _)

theorem off_native_minimal_disjoint_selected_joint_pointwise (extra equal : Bool)
    (r L : ℕ) (base : Offer) :
    ∀ᶠ N : ℕ in atTop,∀ i<lowerCommonSteps N,actualCut (3/20:ℝ) N≤ i →
      ∃ D : ℕ,∀ d≥D,∀ U≤offShortReleaseCutoff L N,
      ∀ R : Graph→ℕ→ℕ→ℕ→Finset DegreeGateHostMarkedObject,
        (∀ G u k a,R G u k a⊆offNativeMinimalDisjointSideRoster
          extra equal N d (k+a) (k+(u-k-a)) k G base) →
      ∀ b∈Icc (0:ℝ) 1,
        guardedHostMean (physicalCompleteOffers N) (offLongRootJointGuard r N)
          (fun G=>|offNativeMinimalDisjointDialOn N d U G base b R|)
          i 0 (physicalCompleteGraph N)≤offNativeMinimalDisjointJointPrice extra L N i := by
  filter_upwards [off_native_minimal_disjoint_owner_abs_mass extra equal L base,
    off_short_release_actual_gradient_bound,off_short_release_deep_guard_live_lower,
    off_short_release_actual_harmonic_grid,eventually_ge_atTop (12:ℕ)] with N hMom hGrad hLive hGrid hN
  intro i hi hBand
  obtain ⟨D,hD⟩ := hMom i hi.le
  refine ⟨D+offShortReleaseCutoff L N+1,?_⟩
  intro d hd U hU R hR b hb
  let T := physicalCompleteOffers N
  let J := offShortReleaseCutoff L N
  let C := offShortReleaseGradientBound N i
  let M := offShortReleaseLiveFloor N i
  let P := offLongRootJointGuard r N
  let Q := offShortReleaseGood N
  let h := wheelCutDensity N (lowerCommonM₀ N) i
  have hc : 0≤C := by unfold C offShortReleaseGradientBound bflSignedWeight; positivity
  have hh : 0<h := by
    have hi' : i≤actualCut offDeepEta N := by
      have hEta : sharedCutEta=offDeepEta := by norm_num [sharedCutEta,offDeepEta]
      rw [←hEta]
      exact hi.le
    have hLo := (wheel_integerCut_corridor hN (show 0≤offDeepEta by norm_num [offDeepEta])
      (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hi').2.2.1
    exact (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _).trans_le hLo
  have hm : 0<M := by
    have hR : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hi.le
    have he : 0<lowerCommonM₀ N-3*(i:ℝ) := by linarith only [hGrid.1,hR]
    change 0<(lowerCommonM₀ N-3*(i:ℝ))*h/6
    positivity
  have hFactor : 0≤2*C/M := by positivity
  let V (G : Graph) := offNativeMinimalDisjointSideAbsMass extra equal N d J G base b
  have hMass (G : Graph) : offNativeMinimalDisjointAbsMassOn N d U G b R≤V G := by
    calc
      _ ≤ offNativeMinimalDisjointSideAbsMass extra equal N d U G base b := by
        unfold offNativeMinimalDisjointSideAbsMass offNativeMinimalDisjointAbsMassOn
        exact Finset.sum_le_sum fun u _=>Finset.sum_le_sum fun k _=>Finset.sum_le_sum fun a _=>
          Finset.sum_le_sum_of_subset_of_nonneg (hR G u k a) (fun _ _ _=>abs_nonneg _)
      _ ≤ _ := by
        unfold V offNativeMinimalDisjointSideAbsMass offNativeMinimalDisjointAbsMassOn
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _=>by
          exact Finset.sum_nonneg fun k _=>Finset.sum_nonneg fun a _=>Finset.sum_nonneg fun z _=>abs_nonneg _)
        intro u hu
        obtain ⟨hZero,hMem⟩ := Finset.mem_erase.mp hu
        exact Finset.mem_erase.mpr ⟨hZero,Finset.mem_range.mpr
          ((Finset.mem_range.mp hMem).trans_le (Nat.succ_le_succ hU))⟩
  have hPoint (G : Graph) (hg : P (0+i) G) :
      |offNativeMinimalDisjointDialOn N d U G base b R|≤(2*C/M)*V G := by
    have hG : offShortReleaseGood N i G := by simpa only [Nat.zero_add] using hg.1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hMass G) hFactor)
    unfold offNativeMinimalDisjointDialOn offNativeMinimalDisjointAbsMassOn
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _=>?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _=>?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _=>?_)
    have he : ∀ z∈R G u k a,z.1∈G.toFinset :=
      fun z hz=>off_native_minimal_disjoint_side_has_root extra equal N d _ _ k G base z (hR G u k a hz)
    have hRow := off_short_native_signed_row_gradient N d G (R G u k a) G.toFinset
      (offShortReleaseActualGradient N base G) b C M hc hm (hLive i G hG.1) he
      (fun e _=>hGrad i G hG.1 base e)
    refine hRow.trans (mul_le_mul_of_nonneg_left ?_ hFactor)
    calc
      _ ≤ ∑ e∈G.toFinset,∑ z∈(R G u k a).filter (fun z=>z.1=e),
        |degreeGateNativeMarkedCoefficient N d G 1 b z| :=
        Finset.sum_le_sum fun _ _=>Finset.abs_sum_le_sum_abs _ _
      _ = _ := Finset.sum_fiberwise_of_maps_to he _
  refine (degree_gate_guarded_mean_mono_terminal T P
    (fun G=>|offNativeMinimalDisjointDialOn N d U G base b R|) (fun G=>(2*C/M)*V G)
    i 0 (physicalCompleteGraph N) hPoint).trans ?_
  rw [guardedHostMean_mul]
  have hStopped := off_native_minimal_nonnegative_guard_comparison T P Q
    (fun _ _ h=>h.1) V
    (fun G=>by
      unfold V offNativeMinimalDisjointSideAbsMass offNativeMinimalDisjointAbsMassOn
      exact Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>
        Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>abs_nonneg _)
    i (physicalCompleteGraph N)
  refine (mul_le_mul_of_nonneg_left (hStopped.trans (hD d hd b hb)) hFactor).trans_eq ?_
  cases extra <;> simp [offNativeMinimalDisjointJointPrice,offNativeMinimalDisjointWidth,
    offNativeTwoExtraBandWidth,hBand,C,M]

theorem off_native_minimal_disjoint_selected_joint_annealed (extra equal : Bool)
    (r L : ℕ) (base : Offer) :
    ∀ᶠ N : ℕ in atTop,∀ i<lowerCommonSteps N,actualCut (3/20:ℝ) N≤ i →
      ∃ D : ℕ,∀ d≥D,∀ R : Graph→ℕ→ℕ→ℕ→Finset DegreeGateHostMarkedObject,
        (∀ G u k a,R G u k a⊆offNativeMinimalDisjointSideRoster
          extra equal N d (k+a) (k+(u-k-a)) k G base) →
        guardedHostMean (physicalCompleteOffers N) (offLongRootJointGuard r N)
          (fun G=>|∫ b in (0:ℝ)..1,(1-b)*offNativeMinimalDisjointDialOn
            N d (longInjectiveMiddleLogCut N 10) G base b R|)
          i 0 (physicalCompleteGraph N)≤offNativeMinimalDisjointJointPrice extra L N i := by
  filter_upwards [off_native_minimal_disjoint_selected_joint_pointwise extra equal r L base,
    off_native_minimal_disjoint_common_cut_le_owner L] with N hPay hU
  intro i hi hBand
  obtain ⟨D,hD⟩ := hPay i hi hBand
  refine ⟨D,?_⟩
  intro d hd R hR
  let U := longInjectiveMiddleLogCut N 10
  let F := fun G b=>offNativeMinimalDisjointDialOn N d U G base b R
  have hCont (G : Graph) : Continuous (F G) := by
    unfold F offNativeMinimalDisjointDialOn
    apply continuous_finset_sum
    intro u _
    apply continuous_finset_sum
    intro k _
    apply continuous_finset_sum
    intro a _
    let A := R G u k a
    change Continuous (fun dial => offNativeRetainedDialScore N d G A (offShortReleaseActualGradient N base G) dial)
    simpa only [offNativeRetainedDialScore,mul_div_assoc] using
      ((continuous_const : Continuous (fun _ : ℝ => (2:ℝ))).mul
        (off_native_retained_signed_dial_continuous N d G A (offShortReleaseActualGradient N base G) 1))
  exact off_native_guarded_integrated_cost_bound (physicalCompleteOffers N) (offLongRootJointGuard r N)
    F hCont i 0 (physicalCompleteGraph N) _ (hD d hd U hU R hR)

theorem off_native_minimal_disjoint_joint_price_tendsto (extra : Bool) (L : ℕ) :
    Tendsto (fun N=>(∑ i∈range (lowerCommonSteps N),offNativeMinimalDisjointJointPrice extra L N i)/
      (N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  cases extra
  · simpa [offNativeMinimalDisjointJointPrice,offNativeMinimalDisjointWidth] using
      off_native_minimal_ordinary_actual_harmonic L
  · simpa [offNativeMinimalDisjointJointPrice] using off_native_minimal_two_extra_actual_harmonic L

#print axioms off_native_minimal_disjoint_selected_joint_annealed
#print axioms off_native_minimal_disjoint_joint_price_tendsto
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
