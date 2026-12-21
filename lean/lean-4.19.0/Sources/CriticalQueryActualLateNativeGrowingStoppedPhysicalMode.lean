module

public import CriticalQueryActualLateNativePhysicalHoleMode
public import CriticalQueryActualLateNativeGrowingStoppedHolePerron
@[expose] public section

/-! The positive mode belongs to the physical residual hole of the
stopped native integer/endpoint tape. Its growth rate is calibrated
to the same global-activity ER reference; only the stated true variance
gate remains external to this theorem. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization FIFO JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

set_option maxHeartbeats 3500000 in
theorem native_stopped_physical_mode_raw_roster
    (a ε M : ℝ) (ha : (3/4:ℝ)≤a) (ha' : a<4/5) (hε : 0<ε) (hM : 0≤M) :
    ∀ᶠ n : ℕ in atTop, ∀ (z : OriginalRank n) (r : ℕ),
    let R := √(n:ℝ)
    let L := √(nativeFIFOSpectralScale n)
    let G := terminalSampleHost n z
    let T := nativeDensityTunedHorizon n a
    let q := nativeActualTerminalQ n z
    (R≤(r:ℝ) ∧ (r:ℝ)≤2*R ∧ r≤n ∧ |(r:ℝ)*q-1|≤R^(-1/3+nativeCriticalEnergyTolerance a)) →
    nativeFIFOHostBad n (nativeFIFOCap n ((1-a)/4)) z=false →
    nativeActualTerminalEnergy n z≤R^(3+nativeCriticalEnergyTolerance a/4) →
    ∀ (j : ℕ) (hr : r≤(univ : Finset (Fin n)).card), j≤T →
    ∀ w : Path (IntegerAction n×OrderedArrival n (Fin n)) j,
      0<(orderedTrueTape G n j (initCanonical univ r hr)).mass w →
      firstLateEmpty (nativeLateStart T) j (mapPath Prod.fst j w)=some j →
      let F := orderedForwardCursor G n j (initCanonical univ r hr) w
      let H := F.state.unseen
      let d := forestActualMeanDegree H G
      ∀ v : ℝ, 0≤v → v≤M*R^(2*(a-1)) →
      (∑ x∈H,(forestHostDegree H (forestAdjMatrix G) x-d)^2)≤(H.card:ℝ)*d^2*v →
      ∃ lam : ℝ, ∃ ψ : H→ℝ, NativePhysicalHoleMode G H L d v lam ψ ∧
        |(F.quota:ℝ)*lam/(H.card:ℝ)-(F.quota:ℝ)*q|≤ε*R^(a-1) ∧
        R^(a-1)/128≤1-(F.quota:ℝ)*lam/(H.card:ℝ) ∧
        1-(F.quota:ℝ)*lam/(H.card:ℝ)≤(9/2)*R^(a-1) := by
  have ha0 : 0<a := by linarith
  have ha1 : a<1 := by linarith
  filter_upwards [native_terminal_closed_hole_has_perron_mode a M ha1 hM,
    native_stopped_hole_perron_raw_roster a ε M ha ha' hε hM,
    native_tuned_horizon_eventually a ha0,eventually_ge_atTop (1:ℕ)] with n hMode hMargin hT hn
  intro z r
  dsimp only
  intro hRaw hGate hEnergy j hr hj w hw hStop v hv hvU hVar
  let R := √(n:ℝ)
  let L := √(nativeFIFOSpectralScale n)
  let G := terminalSampleHost n z
  let T := nativeDensityTunedHorizon n a
  let F := orderedForwardCursor G n j (initCanonical univ r hr) w
  let H := F.state.unseen
  let d := forestActualMeanDegree H G
  obtain ⟨hG,hS,_⟩ := native_fifo_host_gate_extract z hGate
  have hnN : 0<n := by omega
  have hrL : R≤(r:ℝ) := hRaw.1
  have hTU : (T:ℝ)≤R^a := hT.2
  have hR : 1≤R := by
    have hh : (1:ℝ)≤n := by exact_mod_cast hn
    simpa only [R,Real.sqrt_one] using Real.sqrt_le_sqrt hh
  have hTr : T≤r := by
    have hh := hTU.trans ((Real.rpow_le_rpow_of_exponent_le hR ha1.le).trans_eq (Real.rpow_one R))
    exact_mod_cast hh.trans hrL
  have hCap (x : Fin n) : (hostHits G x (univ : Finset (Fin n))).card≤n+2 := by
    have hh := card_le_card (subset_univ (hostHits G x (univ : Finset (Fin n))))
    rw [card_univ,Fintype.card_fin] at hh
    omega
  let x : Fin n := ⟨0,hnN⟩
  obtain ⟨_,hHole,_,hP,_⟩ := native_actual_late_stop_is_closed_physical_hole G n r
    (nativeLateStart T) j hr (hj.trans hTr) x hCap w hw hStop
  change H=residualClosedHole G univ F.state.processed at hHole
  have hPu : (F.state.processed.card:ℝ)≤R^a := by
    have hh : (F.state.processed.card:ℝ)≤T := by exact_mod_cast hP.trans hj
    exact hh.trans hTU
  have hm : ∃ lam : ℝ, ∃ ψ : H→ℝ, NativePhysicalHoleMode G H L d v lam ψ := by
    change (∑ x∈H,(forestHostDegree H (forestAdjMatrix G) x-forestActualMeanDegree H G)^2)≤
      (H.card:ℝ)*(forestActualMeanDegree H G)^2*v at hVar
    change ∃ lam : ℝ, ∃ ψ : H→ℝ,
      NativePhysicalHoleMode G H L (forestActualMeanDegree H G) v lam ψ
    rw [hHole] at hVar ⊢
    exact hMode z F.state.processed hGate hPu v hv hvU hVar
  obtain ⟨lam,ψ,hψ⟩ := hm
  exact ⟨lam,ψ,hψ,hMargin z r hRaw hG hS hEnergy j hr hj w hw hStop lam v hv hvU hψ.1 hψ.2.1⟩

#print axioms native_stopped_physical_mode_raw_roster
end
end JSP960.CriticalQuery.FixedSample

