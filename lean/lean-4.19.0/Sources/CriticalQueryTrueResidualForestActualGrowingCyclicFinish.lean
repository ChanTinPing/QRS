module

public import CriticalQueryTrueResidualForestActualCyclicNativeBound
public import CriticalQueryTrueResidualForestActualGrowingPhysicalFinish
public import CriticalQueryTrueResidualForestActualCyclicScoreMean
public import CriticalQueryTrueResidualForestActualNativeSupPower
public import CriticalQueryActualLateNativeGrowingLongCoreActual
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Topology Predictable Poissonization Reference SimpleGraph
open scoped Classical
noncomputable section

set_option maxHeartbeats 2200000 in
theorem native_0795_true_cyclic_forest_debt_eventually_raw_roster
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (z : OriginalRank n) (r : ℕ),
      let R := √(n:ℝ)
      let a := (159/200:ℝ)
      let G := terminalSampleHost n z
      let M := FixedRawHostWindow.mean G
      let q := M/((n:ℝ)-1)

      let T := nativeDensityTunedHorizon n a
      (R≤(r:ℝ) ∧ (r:ℝ)≤2*R ∧ r≤n ∧
      |(r:ℝ)*nativeActualTerminalQ n z-1|≤R^(-1/3+nativeCriticalEnergyTolerance a)) →
      nativeRMSHostBad n 1 z=false →
      nativeActualTerminalEnergy n z≤R^(3+nativeCriticalEnergyTolerance a/4) →
      ∀ (hr : r≤(univ : Finset (Fin n)).card) (d₀ : Fin n) (hq : 0<q) (h1 : q<1),
      let init := initCanonical univ r hr
      nativeStoppedWeightedCost G init n (nativeLateStart T) T (fun j w=>
        let F := orderedForwardCursor G n j init w
        let L := nativeHostHoleLabelledLaw G F.state.unseen F.quota F.valid d₀
        let ref := fun C' => nativeAcyclicERForestLaw F.quota C' q hq h1
        nativeCycleConditionalTV F.quota L (nativeLabelledCycleKey F.quota (nativeResidualCoreLengths0795 n)) ref
      )≤ε := by
  classical
  obtain ⟨β,hβ,hβ',hβGate⟩ := native_original_terminal_degree_sup_power
  obtain ⟨C,hC,pow,hpow,hLocal⟩ := native_cyclic_stopped_forest_local_bound β hβ hβ'
  have hWidth := hLocal.mono (fun _ h=>h.1)
  have hFinish := native_stopped_forest_physical_finish_raw_roster pow β C (ε/2)
    hpow hβ hC.le (by positivity) hβGate hWidth
  have hLong := native_0795_actual_forest_gate_long_core_raw_roster 1 (by norm_num) 1

  have hTime := native_tuned_horizon_eventually (159/200) (by norm_num)
  have hNeg := (native_sqrt_negative_power_tendsto (-1) (by norm_num)).eventually
    (eventually_le_nhds (show 0<ε/2 by positivity))
  filter_upwards [hFinish,hLocal,hLong,hTime,hNeg,eventually_ge_atTop (1:ℕ)] with
    n hFinish hLocal hLong hTime hNeg hn
  intro z r
  dsimp only
  intro hRaw hG hU hr d₀ hq h1
  let R := √(n:ℝ)
  let a := (159/200:ℝ)
  let G := terminalSampleHost n z
  let M := FixedRawHostWindow.mean G
  let q := M/((n:ℝ)-1)

  let T := nativeDensityTunedHorizon n a
  let J := nativeLateStart T
  let m := nativeLateForestComponentCap n
  let K := 3*m
  let N := (univ : Finset (Fin n))
  let d := ⌈(n:ℝ)^pow⌉₊
  let eH := 40*((2*d+5:ℕ):ℝ)^2*R^(-93/100:ℝ)
  let eC := C*R^(-17/20:ℝ)
  let init := initCanonical N r hr
  let Λ := nativeResidualCoreLengths0795 n
  let debt (j : ℕ) (u : Path (IntegerAction n×OrderedArrival n (Fin n)) j) :=
    let F := orderedForwardCursor G n j init u
    nativeCycleConditionalTV F.quota (nativeHostHoleLabelledLaw G F.state.unseen F.quota F.valid d₀)
      (nativeLabelledCycleKey F.quota Λ) (fun C'=>nativeAcyclicERForestLaw F.quota C' q hq h1)
  change nativeStoppedWeightedCost G init n J T debt≤ε
  have hR1 : 1≤R := by
    have h : (1:ℝ)≤n := by exact_mod_cast hn
    simpa only [R,Real.sqrt_one] using Real.sqrt_le_sqrt h
  have hHost : nativeFIFOHostBad n (nativeFIFOCap n (1/4000)) z=false := by
    have hh := (Bool.or_eq_false_iff.mp hG).1
    exact hh
  obtain ⟨hDegGate,hSpec,_⟩ := native_fifo_host_gate_extract z hHost
  have hrL := hRaw.1
  have hrU := hRaw.2.1
  have hTr : T≤r := by
    have h := hTime.2.trans ((Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num : a≤1)).trans_eq (Real.rpow_one R))
    exact_mod_cast h.trans hrL
  have hCap (x : Fin n) : (hostHits G x N).card≤n+2 := by
    have h := card_le_card (subset_univ (hostHits G x N))
    rw [card_univ,Fintype.card_fin] at h
    omega
  obtain ⟨hr',Δ,B,E,hΔ,hB,hK,hDeg,hCode,hML,hMU,hE,hSection⟩ := hFinish z r hRaw hG hU
  have hEq : hr'=hr := Subsingleton.elim _ _
  subst hr'
  have h := hSection (fun j w=>debt j w-R^(-1:ℝ)) (by
    intro j hj u hu hStop
    let F := orderedForwardCursor G n j init u
    obtain ⟨_,hHole,_,_,hQuota⟩ :=
      native_actual_late_stop_is_closed_physical_hole G n r J j hr (hj.trans hTr) d₀ hCap u hu hStop
    let H := F.state.unseen
    let U := residualClosedHole G N F.state.processed
    have hHK : F.state.unseen=U := hHole
    change F.state.processed.card+F.quota=r at hQuota
    have hk : (F.quota:ℝ)≤2*R := (by exact_mod_cast (show F.quota≤r by omega) : (F.quota:ℝ)≤r).trans hrU
    let : Fintype (Fin F.quota↪↥H) := Fintype.ofFinite _
    let : Nonempty (Fin F.quota↪↥H) := physical_rank_injection_nonempty H F.quota F.valid
    let I := uniformFinite (Fin F.quota↪↥H)
    let Fail := fun e : Fin F.quota↪↥H=>
      (nativeCyclicFineInjectionKey G H F.quota Λ e).2.2≠true
    have hL : pathMean I (fun e=>if Fail e then (1:ℝ) else 0)≤R^(-1:ℝ) :=
      @hLong z r hRaw hG hU j hr hj u hu hStop _ _
    have hProb : eventProb (uniformFinite (Fin F.quota↪↥H))
        (fun e=>(nativeCyclicFineInjectionKey G H F.quota Λ e).2.2≠true)≤R^(-1:ℝ) := by
      refine le_trans ?_ hL
      apply le_of_eq
      unfold eventProb pathMean
      apply Finset.sum_congr rfl
      intro x _
      change (@ite ℝ (Fail x) (Classical.propDecidable _) (I.mass x) 0)=_
      by_cases hx : Fail x
      · simp only [ite_eq_left hx,mul_one]
      · simp only [ite_eq_right hx,mul_zero]
    let Q := fun S=>forestOriginalSliceDensityError G N (F.state.processed∪S) Δ K
      (M/(n:ℝ)) E ((n:ℝ)/8)+1/(n:ℝ)
    let bad := fun S=>forestOriginalBadSource G N (F.state.processed∪S) R M E (R^(1-β)) K
    have htv (H' : Finset (Fin n)) (hH' : H'=U) (hN : F.quota≤H'.card)
        [Fintype (Fin F.quota↪↥H')] [Nonempty (Fin F.quota↪↥H')] :
        nativeCycleConditionalTV F.quota (nativeHostHoleLabelledLaw G H' F.quota hN d₀)
          (nativeLabelledCycleKey F.quota Λ) (fun C'=>nativeAcyclicERForestLaw F.quota C' q hq h1)≤
        Real.sqrt (pathMean (retainedSliceLaw H' F.quota hN)
          (nativeCyclicPhysicalLocalScore G Q bad R eH eC d m))+
        eventProb (uniformFinite (Fin F.quota↪↥H'))
          (fun e=>(nativeCyclicFineInjectionKey G H' F.quota Λ e).2.2≠true) := by
      subst H'
      exact hLocal.2 z F.state.processed Λ F.quota Δ B K m M E d₀ hSpec hk hK (by unfold K; omega)
        hΔ hB hDeg hCode hML hMU hE hN hq h1
    have ht := htv H hHK F.valid
    rw [native_cyclic_physical_local_score_mean] at ht
    apply sub_le_iff_le_add.mpr
    apply ht.trans
    apply add_le_add _ hProb
    apply le_of_eq
    congr! 12)
  have hm := native_stopped_weighted_cost_add G init n J T
    (fun j w=>debt j w-R^(-1:ℝ)) (fun _ _=>R^(-1:ℝ))
  have hSplit : nativeStoppedWeightedCost G init n J T debt=
    nativeStoppedWeightedCost G init n J T (fun j w=>debt j w-R^(-1:ℝ))+
      nativeStoppedWeightedCost G init n J T (fun _ _=>R^(-1:ℝ)) := by
    convert hm using 2
    funext j w
    exact (sub_add_cancel _ _).symm
  rw [hSplit]
  have hT := native_stopped_weighted_cost_constant G init n J T (R^(-1:ℝ)) (by positivity)
  linarith only [h,hT,hNeg]

#print axioms native_0795_true_cyclic_forest_debt_eventually_raw_roster
end
end JSP960.CriticalQuery.FixedSample

