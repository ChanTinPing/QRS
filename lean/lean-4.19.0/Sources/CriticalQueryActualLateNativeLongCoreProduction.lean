module

public import CriticalQueryActualLateNativeLongCorePerron
public import CriticalQueryActualLateNativeLongCoreNumbers
public import CriticalQueryActualLateNativeStoppedModeGate
public import CriticalQueryPhysicalUniformRank
@[expose] public section

/-! The nonforest remainder on the true side is superpolynomially small
at the actual .795 production stop on the same existing host gates. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Real FIFO Predictable Poissonization JSP960.BookJointSurvival.Timeline
open JSP960.TerminalDegreeAdaptive JSP960.CodegreeMomentAssembly
open scoped Topology Classical
noncomputable section

def nativeResidualCoreCut0795 (n : ℕ) : ℕ := ⌈(√(n:ℝ))^(21/100:ℝ)⌉₊

def nativeResidualCoreLengths0795 (n : ℕ) : Finset ℕ :=
  (range (nativeResidualCoreCut0795 n + 1)).filter (fun l=>3≤l)

set_option maxHeartbeats 3200000 in
theorem native_0795_actual_forest_gate_long_core
    (t ε : ℝ) (hε : 0<ε) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n,
    let R := √(n:ℝ)
    let a := (159/200:ℝ)
    let G := terminalSampleHost n z
    let r := nativeDensityTunedSize n z t
    let T := nativeDensityTunedHorizon n a
    nativeRMSHostBad n ε z=false →
    nativeActualTerminalEnergy n z≤R^(3+nativeCriticalEnergyTolerance a/4) →
    ∀ (j : ℕ) (hr : r≤(univ : Finset (Fin n)).card), j≤T →
    ∀ w : Path (IntegerAction n×OrderedArrival n (Fin n)) j,
      0<(orderedTrueTape G n j (initCanonical univ r hr)).mass w →
      firstLateEmpty (nativeLateStart T) j (mapPath Prod.fst j w)=some j →
      let F := orderedForwardCursor G n j (initCanonical univ r hr) w
      let H := F.state.unseen
      ∀ [Fintype (Fin F.quota↪↥H)] [Nonempty (Fin F.quota↪↥H)],
      pathMean (uniformFinite (Fin F.quota↪↥H)) (fun e=>
        if (nativeCyclicFineInjectionKey G H F.quota (nativeResidualCoreLengths0795 n) e).2.2≠true then
          (1:ℝ) else 0)≤R^(-c) := by
  have hs : Tendsto (fun n : ℕ=>√(n:ℝ)) atTop atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).comp tendsto_natCast_atTop_atTop
  have hSmall : ∀ᶠ R : ℝ in atTop, (9/2:ℝ)*R^(-41/200:ℝ)<1 := by
    have hc : Tendsto (fun _ : ℝ => (9/2:ℝ)) atTop (𝓝 (9/2:ℝ)) := tendsto_const_nhds
    have h0 : Tendsto (fun R : ℝ=>(9/2:ℝ)*R^(-(41/200):ℝ)) atTop
        (𝓝 (0:ℝ)) := by
      simpa only [mul_zero] using hc.mul
        (tendsto_rpow_neg_atTop (show 0<(41/200:ℝ) by norm_num))
    have hE := (tendsto_order.1 h0).2 1 (by norm_num)
    simpa only [neg_div] using hE
  filter_upwards [native_tuned_stopped_mode_0795_gate t ε hε,hs.eventually (native_long_core_0795_numbers c),
    hs.eventually hSmall,eventually_ge_atTop (1:ℕ)] with n hMode hN hS hn
  intro z
  dsimp only
  intro hG hU j hr hj w hw hstop
  let G := terminalSampleHost n z
  let r := nativeDensityTunedSize n z t
  let F := orderedForwardCursor G n j (initCanonical univ r hr) w
  let H := F.state.unseen
  let R := √(n:ℝ)
  intro _ _
  obtain ⟨v,lam,ψ,hv,hvE,hE,_,hLow,hHigh⟩ := hMode z hG hU j hr hj w hw hstop
  let ν := ((F.quota:ℝ)/H.card)*lam
  have hEq : ν=(F.quota:ℝ)*lam/(H.card:ℝ) := by unfold ν; ring
  have hLow' : R^(-41/200:ℝ)/128≤1-ν := by
    rw [hEq]
    simpa only [R,show (159/200:ℝ)-1= -41/200 by norm_num] using hLow
  have hHigh' : 1-ν≤(9/2:ℝ)*R^(-41/200:ℝ) := by
    rw [hEq]
    simpa only [R,show (159/200:ℝ)-1= -41/200 by norm_num] using hHigh
  have hPos : 0<ν := by dsimp only [R] at hHigh'; linarith only [hHigh',hS]
  have hν' : ν<1 := by
    have hp : 0<R^(-41/200:ℝ)/128 := by unfold R; positivity
    linarith only [hp,hLow']
  have hPos0 : 0<((F.quota:ℝ)/H.card)*lam := hPos
  have hl : 0<lam := pos_of_mul_pos_right hPos0 (by positivity)
  have hq : 0<F.quota := by
    by_contra hnQ
    have hzero : F.quota=0 := by omega
    simp [ν,hzero] at hPos
  have hT := native_fine_acyclic_failure_perron G H F.quota (nativeResidualCoreCut0795 n)
    F.valid hq lam hl ψ (fun x=>by have hx:=hE.2.2.1 x; linarith only [hx.1]) hE.2.2.2.1 hν'
  refine hT.trans ?_
  have hCard : (H.card:ℝ)≤R^2 := by
    unfold R
    rw [Real.sq_sqrt (by positivity)]
    exact_mod_cast (show H.card≤n by simpa using (card_le_univ H))
  have hCeil : R^(21/100:ℝ)≤(nativeResidualCoreCut0795 n:ℝ) := Nat.le_ceil _
  exact hN _ _ _ (by positivity) hCard hCeil hPos.le hLow'

#print axioms native_0795_actual_forest_gate_long_core
end
end JSP960.CriticalQuery.FixedSample

