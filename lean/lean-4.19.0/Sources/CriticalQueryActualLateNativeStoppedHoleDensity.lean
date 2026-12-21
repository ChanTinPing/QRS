module

public import CriticalQueryActualLateNativeHoleDensityScales
public import CriticalQueryActualLateNativePhysicalHoleScale
@[expose] public section

/-! The retained quota times the genuine physical-hole density has
the same subcritical scale as quota times the global terminal density.
The centering holds uniformly on all positive first-late-empty tapes,
on the actual spectral, terminal-degree and production-energy gates. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization FIFO JSP960.BookJointSurvival.Timeline
open JSP960.TerminalDegreeAdaptive
open scoped Topology
noncomputable section

set_option maxHeartbeats 2600000 in
theorem native_tuned_stopped_hole_density
    (a t ε : ℝ) (ha : (3/4:ℝ)≤a) (ha' : a<4/5) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z : OriginalRank n,
    let R := √(n:ℝ)
    let G := terminalSampleHost n z
    let r := nativeDensityTunedSize n z t
    let T := nativeDensityTunedHorizon n a
    let q := nativeActualTerminalQ n z
    terminalHostDegreeBad n z=false → nativeFIFOSpectralBad n z=false →
    nativeActualTerminalEnergy n z≤R^(3+nativeCriticalEnergyTolerance a/4) →
    ∀ (j : ℕ) (hr : r≤(univ : Finset (Fin n)).card), j≤T →
    ∀ w : Path (IntegerAction n×OrderedArrival n (Fin n)) j,
      0<(orderedTrueTape G n j (initCanonical univ r hr)).mass w →
      firstLateEmpty (nativeLateStart T) j (mapPath Prod.fst j w)=some j →
      let F := orderedForwardCursor G n j (initCanonical univ r hr) w
      let H := F.state.unseen
      let d := forestActualMeanDegree H G
      H=residualClosedHole G univ F.state.processed ∧ (n:ℝ)/2≤(H.card:ℝ) ∧
      R^(a-1)/64≤1-(F.quota:ℝ)*q ∧ 1-(F.quota:ℝ)*q≤3*R^(a-1) ∧
      |(F.quota:ℝ)*d/(H.card:ℝ)-(F.quota:ℝ)*q|≤ε*R^(a-1) := by
  let η := nativeCriticalEnergyTolerance a
  have hηU : η≤1/1000 := min_le_left _ _
  have hη : 0<η := lt_min (by norm_num) (by linarith)
  have hηa : η/4<a := by linarith only [hηU,ha]
  filter_upwards [native_density_tuned_window_eventually t η hη,
    native_tuned_horizon_eventually a (by linarith : 0<a),
    native_subcritical_quota_at_late_stop a η ha ha' hη.le hηU,
    native_physical_closed_hole_scale a (by linarith : a<1),
    native_terminal_hole_density_small a η (ε/2) hηa (by positivity),
    native_physical_nominal_denominator_slack a (ε/2) (by linarith : 0≤a) (by positivity),
    terminal_host_degree_radius_small (1/32) (by norm_num),
    eventually_ge_atTop (4:ℕ)] with n hWindow hHorizon hQuota hSize hDensity hDen hκ hn
  intro z
  dsimp only
  intro hG hSpec hEnergy j hr hj w hw hStop
  let R := √(n:ℝ)
  let G := terminalSampleHost n z
  let r := nativeDensityTunedSize n z t
  let T := nativeDensityTunedHorizon n a
  let D := FixedRawHostWindow.mean G
  let q := nativeActualTerminalQ n z
  let F := orderedForwardCursor G n j (initCanonical univ r hr) w
  let H := F.state.unseen
  let d := forestActualMeanDegree H G
  have hnN : 0<n := by omega
  have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr hnN
  have hR : 0<R := Real.sqrt_pos.mpr hn0
  have hR1 : 1≤R := by
    have hh : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    simpa only [R,Real.sqrt_one] using Real.sqrt_le_sqrt hh
  have hR2 : R^2=(n:ℝ) := Real.sq_sqrt hn0.le
  have hn4 : (4:ℝ)≤n := by exact_mod_cast hn
  have hn1 : 0<(n:ℝ)-1 := by linarith only [hn4]
  have hD := native_tuned_mean_slack n z hnN hG hκ
  change (2/3:ℝ)*R≤D ∧ D≤(3/4:ℝ)*R at hD
  have hrW := hWindow z hG
  have hTL : R^a/2≤(T:ℝ) := hHorizon.1
  have hTU : (T:ℝ)≤R^a := hHorizon.2
  have hrL : R≤(r:ℝ) := hrW.1
  have hrU : (r:ℝ)≤2*R := hrW.2.1
  have hTle : T≤r := by
    have hh := hTU.trans ((Real.rpow_le_rpow_of_exponent_le hR1 (by linarith : a≤1)).trans_eq
      (Real.rpow_one R))
    exact_mod_cast hh.trans hrL
  have hCap (x : Fin n) : (hostHits G x (univ : Finset (Fin n))).card≤n+2 := by
    have hh := card_le_card (subset_univ (hostHits G x (univ : Finset (Fin n))))
    rw [card_univ,Fintype.card_fin] at hh
    omega
  let x : Fin n := ⟨0,hnN⟩
  obtain ⟨_,hHole,hPlo,hPhi,hPQ⟩ :=
    native_actual_late_stop_is_closed_physical_hole G n r (nativeLateStart T) j hr
      (hj.trans hTle) x hCap w hw hStop
  change H=residualClosedHole G univ F.state.processed at hHole
  have hP : (F.state.processed.card:ℝ)≤R^a := by
    have hs : (F.state.processed.card:ℝ)≤T := by exact_mod_cast hPhi.trans hj
    exact hs.trans hTU
  obtain ⟨hH,hC⟩ := hSize z F.state.processed hG hP
  rw [←hHole] at hH hC
  change F.state.processed.card+F.quota=r at hPQ
  have hFU : (F.quota:ℝ)≤2*R := by
    have hh : (F.quota:ℝ)≤r := by exact_mod_cast (show F.quota≤r by omega)
    exact hh.trans hrU
  have hqL : 1/(2*R)≤q := by
    change 1/(2*R)≤D/((n:ℝ)-1)
    apply (div_le_div_iff₀ (by positivity) hn1).2
    nlinarith only [mul_le_mul_of_nonneg_right hD.1 hR.le,hR2,hn0.le]
  have hqU : q≤2/R := by
    change D/((n:ℝ)-1)≤2/R
    apply (div_le_div_iff₀ hn1 hR).2
    nlinarith only [mul_le_mul_of_nonneg_right hD.2 hR.le,hR2,hn4]
  have hQ := hQuota r T F.state.processed.card F.quota q hrL hrU hTL hTU hqL hqU
    hrW.2.2.2 hPlo (hPhi.trans hj) hPQ
  refine ⟨hHole,hH,hQ.1,hQ.2,?_⟩
  have h1 := hDensity z H F.quota hH hC hFU hEnergy hSpec
  have h2 := hDen D F.quota (by linarith only [hD.1,hR]) (by linarith only [hD.2,hR]) hFU
  change |(F.quota:ℝ)*d/(H.card:ℝ)-(F.quota:ℝ)*D/(n:ℝ)|≤ε/2*R^(a-1) at h1
  have h2rw : (F.quota:ℝ)*q=(F.quota:ℝ)*D/((n:ℝ)-1) := by
    change (F.quota:ℝ)*(D/((n:ℝ)-1))=_
    rw [mul_div_assoc]
  rw [←h2rw] at h2
  have he : (F.quota:ℝ)*d/(H.card:ℝ)-(F.quota:ℝ)*q=
      ((F.quota:ℝ)*d/(H.card:ℝ)-(F.quota:ℝ)*D/(n:ℝ))+
      ((F.quota:ℝ)*D/(n:ℝ)-(F.quota:ℝ)*q) := by ring
  change |(F.quota:ℝ)*d/(H.card:ℝ)-(F.quota:ℝ)*q|≤ε*R^(a-1)
  rw [he]
  exact (abs_add_le _ _).trans (by linarith only [h1,h2])

#print axioms native_tuned_stopped_hole_density
end
end JSP960.CriticalQuery.FixedSample
