module

public import CriticalQueryTrueResidualForestActualNativeStoppedComponents
public import CriticalQueryTrueResidualForestActualSampledUniformDegreePower
public import CriticalQueryActualLateNativeGrowingStoppedHoleDensity
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter FIFO Predictable
open scoped Topology Classical
noncomputable section

theorem native_actual_stopped_forest_degree_tail_raw_roster (pow q : ℝ) (hpow : 0<pow) :
    ∀ᶠ n : ℕ in atTop, ∀ (z : OriginalRank n) (r : ℕ),
    let R := √(n:ℝ)
    let a := (159/200:ℝ)
    let G := terminalSampleHost n z
    let T := nativeDensityTunedHorizon n a
    (R≤(r:ℝ) ∧ (r:ℝ)≤2*R ∧ r≤n ∧
      |(r:ℝ)*nativeActualTerminalQ n z-1|≤R^(-1/3+nativeCriticalEnergyTolerance a)) →
    nativeRMSHostBad n 1 z=false →
    nativeActualTerminalEnergy n z≤R^(3+nativeCriticalEnergyTolerance a/4) →
    ∀ (j : ℕ) (hr : r≤(univ : Finset (Fin n)).card), j≤T →
    ∀ w : Path (IntegerAction n×OrderedArrival n (Fin n)) j,
      0<(orderedTrueTape G n j (initCanonical univ r hr)).mass w →
      firstLateEmpty (nativeLateStart T) j (mapPath Prod.fst j w)=some j →
      let F := orderedForwardCursor G n j (initCanonical univ r hr) w
      let H := F.state.unseen
      let d := ⌈(n:ℝ)^pow⌉₊
      sliceMean H F.quota (fun S=>if ∃ v∈S,d≤(hostHits G v S).card then (1:ℝ) else 0)≤(n:ℝ)^(-q) := by
  have hDens := native_stopped_hole_density_raw_roster (159/200) 1 (by norm_num) (by norm_num) (by norm_num)
  have hWidth := native_forest_sampled_degree_tail_uniform_pow.{0} pow q hpow
  have hHost := native_original_forest_host_caps (1/400) (by norm_num)
  have hHoriz := native_tuned_horizon_eventually (159/200) (by norm_num)
  filter_upwards [hDens,hWidth,hHost,hHoriz,eventually_ge_atTop (1:ℕ)] with n hDens hWidth hHost hHoriz hn
  intro z r
  dsimp only
  intro hRaw hz hU j hr hj w hw hStop
  let R := √(n:ℝ)
  let G := terminalSampleHost n z
  let T := nativeDensityTunedHorizon n (159/200)
  let F := orderedForwardCursor G n j (initCanonical univ r hr) w
  let H := F.state.unseen
  have hGate := (Bool.or_eq_false_iff.mp hz).1
  obtain ⟨hDG,hSG,_⟩ := native_fifo_host_gate_extract z hGate
  have hRL := hRaw.1
  have hR := hRaw.2.1
  obtain ⟨_,hH,_,_,_⟩ := hDens z r hRaw hDG hSG hU j hr hj w hw hStop
  obtain ⟨_,_,Δ,_,hΔ,_,hDeg,_,_⟩ := hHost z hGate
  have hN0 : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hR2 : R^2=n := Real.sq_sqrt hN0.le
  have hH0 : 0<(H.card:ℝ) := (by positivity : 0<(n:ℝ)/2).trans_le hH
  have hHn : H.card≤n := by simpa only [card_univ,Fintype.card_fin] using card_le_card (subset_univ H)
  have hR1 : 1≤R := by unfold R; simpa using Real.sqrt_le_sqrt (show (1:ℝ)≤n by exact_mod_cast hn)
  have hTr : T≤r := by
    have h := hHoriz.2.trans ((Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num : (159/200:ℝ)≤1)).trans_eq (Real.rpow_one R))
    exact_mod_cast h.trans hRL
  have hCap (x : Fin n) : (hostHits G x (univ : Finset (Fin n))).card≤n+2 := by
    have h := card_le_card (subset_univ (hostHits G x (univ : Finset (Fin n))))
    rw [card_univ,Fintype.card_fin] at h
    omega
  obtain ⟨_,_,_,_,hPQ⟩ := native_actual_late_stop_is_closed_physical_hole G n r (nativeLateStart T) j hr
    (hj.trans hTr) ⟨0,by omega⟩ hCap w hw hStop
  change F.state.processed.card+F.quota=r at hPQ
  have hq : F.quota≤r := by omega
  have hRs : (F.quota:ℝ)≤2*R := (show (F.quota:ℝ)≤(r:ℝ) by exact_mod_cast hq).trans hR
  have hh1 : (Δ:ℝ)*((F.quota:ℝ)/(H.card:ℝ))≤8 := by
    have hδ : (F.quota:ℝ)/(H.card:ℝ)≤2*R/((n:ℝ)/2) :=
      (div_le_div_of_nonneg_right hRs hH0.le).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hH)
    refine (mul_le_mul hΔ hδ (by positivity) (by positivity)).trans_eq ?_
    rw [←hR2,Real.sqrt_sq (show 0≤R by positivity)]
    field_simp
    ring
  have hW := hWidth (Fin n) G H F.quota Δ hHn F.valid (hh1.trans (by norm_num))
    (fun x _ => (card_le_card (filter_subset_filter _ (subset_univ H))).trans (hDeg x))
  convert hW using 1
  congr 1
  funext S
  split <;> rfl

#print axioms native_actual_stopped_forest_degree_tail_raw_roster
end
end JSP960.CriticalQuery.FixedSample

