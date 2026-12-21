module

public import CriticalQueryTrueResidualForestActualNativeComponentPowers
public import CriticalQueryActualLateNativeStoppedMode0795
public import CriticalQueryTrueResidualForestActualOriginalNativeHostCaps
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization FIFO JSP960.BookJointSurvival.Timeline
open JSP960.TerminalDegreeAdaptive JSP960.BookPrivateCavity.SameM
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 3300000 in
theorem native_critical_actual_stopped_component_bounds (t q : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ z : OriginalRank n,
    let R := √(n:ℝ)
    let a := (159/200:ℝ)
    let G := terminalSampleHost n z
    let r := nativeDensityTunedSize n z t
    let T := nativeDensityTunedHorizon n a
    nativeRMSHostBad n 1 z=false →
    nativeActualTerminalEnergy n z≤R^(3+nativeCriticalEnergyTolerance a/4) →
    ∀ (j : ℕ) (hr : r≤(univ : Finset (Fin n)).card), j≤T →
    ∀ w : Path (IntegerAction n×OrderedArrival n (Fin n)) j,
      0<(orderedTrueTape G n j (initCanonical univ r hr)).mass w →
      firstLateEmpty (nativeLateStart T) j (mapPath Prod.fst j w)=some j →
      let F := orderedForwardCursor G n j (initCanonical univ r hr) w
      let H := F.state.unseen
      let m := nativeLateForestComponentCap n
      (((3*m):ℕ):ℝ)≤R^(21/50:ℝ) ∧
      sliceMean H F.quota (fun S=>if ∃ v∈S,m≤(rootedSampleComponent G S v).card then (1:ℝ) else 0)≤R^(-q) ∧
      sliceMean H F.quota (fun S=>∑ v∈S,((rootedSampleComponent G S v).card:ℝ)^2)≤
        70000000000*R^(323/200:ℝ) := by
  let a := (159/200:ℝ)
  have hTail := (native_sqrt_negative_power_tendsto (a-1) (by norm_num [a])).eventually
    (eventually_le_nhds (show (0:ℝ)<1/9 by norm_num))
  have hPow := eventual_const_rpow_absorption (c:=2) (show (1/4000:ℝ)<1/2000 by norm_num)
  filter_upwards [native_tuned_stopped_mode_0795 t 1 (by norm_num),native_hole_rms_geometry t,
    native_true_physical_component_power_bounds q,native_original_forest_host_caps 1 (by norm_num),
    native_density_tuned_window_eventually t (1/1000) (by norm_num),
    native_tuned_horizon_eventually a (by norm_num [a]),hTail,hPow,eventually_ge_atTop (16:ℕ)]
    with n hMode hGeo hComp hCap hWin hT hTail hPow hn
  intro z
  dsimp only
  intro hGate hUV j hr hj w hw hStop
  let R := √(n:ℝ)
  let G := terminalSampleHost n z
  let T := nativeDensityTunedHorizon n a
  let r := nativeDensityTunedSize n z t
  let F := orderedForwardCursor G n j (initCanonical univ r hr) w
  let H := F.state.unseen
  let D := FixedRawHostWindow.mean G
  have hPair : nativeFIFOHostBad n (nativeFIFOCap n (1/4000)) z=false ∧ terminalHostSignedGramBad n (1/192) z=false :=
    Bool.or_eq_false_iff.mp hGate
  obtain ⟨hD,hS,hCode⟩ := native_fifo_host_gate_extract z hPair.1
  obtain ⟨hDL,hDU,Δ,B,hΔU,_,hΔ,_,_⟩ := hCap z hPair.1
  have hOne : 1≤Δ := by
    by_cases hΔ0 : Δ=0
    · have hZero (x : Fin n) : (neighbors G x).card=0 := Nat.eq_zero_of_le_zero (hΔ0 ▸ hΔ x)
      have hG0 (x : Fin n) : forestHostDegree univ (forestAdjMatrix G) x=0 := by
        unfold forestHostDegree
        rw [forest_adj_degree_card]
        exact_mod_cast hZero x
      have hD0 : D=0 := by
        unfold D FixedRawHostWindow.mean forestActualMeanDegree forestUniformMean
        simp [hG0]
      have hRp : 0<R := by unfold R; positivity
      linarith only [hDL,hD0,hRp]
    · omega
  have hR1 : 1≤R := by
    simpa only [R,Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ)≤n by exact_mod_cast (show 1≤n by omega))
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hb1 : 1≤(n:ℝ)^(1/4000:ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have hb2 : (nativeFIFOCap n (1/4000):ℝ)<(n:ℝ)^(1/4000:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have hb3 : (nativeFIFOCap n (1/4000):ℝ)≤(n:ℝ)^(1/2000:ℝ) := by linarith only [hPow,hb1,hb2]
  have hCode' (x y : Fin n) : codegreeOff G x y≤(n:ℝ)^(1/2000:ℝ) := (hCode x y).trans hb3
  obtain ⟨v,lam,ψ,hv,hvU,hMode,hCal,hδ,hδU⟩ := hMode z hD hS hPair.2 hCode' hUV j hr hj w hw hStop
  obtain ⟨_,hH,_,_,_⟩ := hGeo z hD hS hUV j hr hj w hw hStop
  have hCap' (x : Fin n) : (hostHits G x (univ : Finset (Fin n))).card≤n+2 := by
    have h := card_le_card (subset_univ (hostHits G x (univ : Finset (Fin n))))
    rw [card_univ,Fintype.card_fin] at h
    omega
  have hWin' := hWin z hD
  have hTr : T≤r := by
    have h := hT.2.trans ((Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num [a])).trans_eq (Real.rpow_one R))
    exact_mod_cast h.trans hWin'.1
  obtain ⟨_,_,_,_,hSum⟩ := native_actual_late_stop_is_closed_physical_hole G n r
    (nativeLateStart T) j hr (hj.trans hTr) ⟨0,by omega⟩ hCap' w hw hStop
  have hre : (F.quota:ℝ)≤r := by
    change F.state.processed.card+F.quota=r at hSum
    exact_mod_cast (show F.quota≤r by omega)
  have hQ0 : 0<F.quota := by
    by_contra hz
    have hF0 : F.quota=0 := Nat.eq_zero_of_not_pos hz
    change 1-(F.quota:ℝ)*lam/(H.card:ℝ)≤(9/2)*R^(a-1) at hδU
    rw [hF0,Nat.cast_zero,zero_mul,zero_div,sub_zero] at hδU
    change R^(a-1)≤1/9 at hTail
    linarith only [hδU,hTail]
  have hδ' : R^(-41/200:ℝ)/128≤1-((F.quota:ℝ)/H.card)*lam := by
    change R^(a-1)/128≤1-(F.quota:ℝ)*lam/(H.card:ℝ) at hδ
    rw [show a-1=(-41/200:ℝ) by norm_num [a],
      show (F.quota:ℝ)*lam/(H.card:ℝ)=((F.quota:ℝ)/H.card)*lam by ring] at hδ
    exact hδ
  have hΨ := hMode.2.2.1
  have hEq := hMode.2.2.2.1
  exact hComp G H F.quota Δ lam ψ hH hQ0 F.valid (hre.trans hWin'.2.1) hOne
    (by linarith only [hΔU,hR1]) hΔ hΨ hEq hδ'

#print axioms native_critical_actual_stopped_component_bounds
end
end JSP960.CriticalQuery.FixedSample
