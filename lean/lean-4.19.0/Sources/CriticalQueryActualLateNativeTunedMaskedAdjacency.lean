module

public import CriticalQueryActualLateNativeMaskedAdjacency
public import CriticalQueryActualLateNativeFullyNominalAdjacency
@[expose] public section

/-! Native, host-calibrated full adjacency projected to an arbitrary
deterministic edge mask at critical support size. No claim is made here
about adaptive masks, or visible-critical bipartite masks on a larger
supercritical support. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference Predictable Filter JSP960.TerminalDegreeAdaptive
open scoped Topology
noncomputable section

def nativeVisibleMaskProjectionError (n : ℕ) : ℝ := Real.exp 128*√(22016/√(n:ℝ))

theorem native_visible_mask_projection_error_vanishes :
    Tendsto nativeVisibleMaskProjectionError atTop (𝓝 0) := by
  have h := (((native_sqrt_negative_power_tendsto (-1) (by norm_num)).const_mul (22016:ℝ)).sqrt).const_mul
    (Real.exp 128)
  change Tendsto (fun n : ℕ=>Real.exp 128*√(22016/√(n:ℝ))) atTop (𝓝 0)
  simpa [Real.rpow_neg (Real.sqrt_nonneg _),div_eq_mul_inv,Real.sqrt_mul (by norm_num : (0:ℝ)≤22016)] using h

set_option maxHeartbeats 2300000 in
theorem native_true_critical_deterministic_mask_conditional
    (a t : ℝ) (ha : (3/4:ℝ)≤a) (ha' : a<4/5) :
    ∃ η ξ : ℝ,∃ E : ℕ→ℝ,η=nativeCriticalEnergyTolerance a ∧ 0<η ∧ 0<ξ ∧ Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n,
      nativeFIFOHostBad n (nativeFIFOCap n ξ) z=false →
      ∀ d : Fin n,
      let G := terminalSampleHost n z
      let D := FixedRawHostWindow.mean G
      let q := D/((n:ℝ)-1)
      let R := √(n:ℝ)
      let r := nativeDensityTunedSize n z t
      let T := nativeDensityTunedHorizon n a
      (euclid (fun x=>degreeReal G x-D))^2≤R^(3+η/4) →
      ∃ hr : r≤(univ : Finset (Fin n)).card,∃ hq : 0<q,∃ h1 : q<1,
      ∀ M : Finset (Finset (Fin r)), M⊆(univ : Finset (Fin r)).powersetCard 2 →
      ∃ hM : 0<eventProb (bitField (E:=↥M) q hq.le h1.le) (nativeVisibleMaskGood univ M),
      ∀ ε : ℝ,0≤ε →
      nativeActualStopHoleTV G (initCanonical univ r hr) n (nativeLateStart T) T d q hq h1≤ε →
      EventTVBound (mapLaw (nativeHostHoleLabelledLaw G univ r hr d) (nativeAdjacencyMaskProjection M)).mass
        (nativeVetoNormalizedLaw (bitField (E:=↥M) q hq.le h1.le) (nativeVisibleMaskGood univ M) hM).mass
        (ε+E n) := by
  obtain ⟨η,ξ,E,hEq,hη,hξ,hE,hNative⟩ := native_critical_adjacency_at_density_tuned_size a t ha ha'
  let E' := fun n=>E n+nativeVisibleMaskProjectionError n
  have hE' : Tendsto E' atTop (𝓝 0) := by
    simpa only [add_zero] using hE.add native_visible_mask_projection_error_vanishes
  refine ⟨η,ξ,E',hEq,hη,hξ,hE',?_⟩
  filter_upwards [hNative,native_density_tuned_window_eventually t η hη,
    native_nominal_veto_large_eventually,eventually_ge_atTop (64:ℕ),
    terminal_host_degree_radius_small (1/32) (by norm_num)] with n hNative hTune hLarge hn hκ
  intro z hz d
  dsimp only
  intro hEnergy
  obtain ⟨hr,hq,h1,hComp⟩ := hNative z hz d hEnergy
  let G := terminalSampleHost n z
  let D := FixedRawHostWindow.mean G
  let q := D/((n:ℝ)-1)
  let r := nativeDensityTunedSize n z t
  let R := √(n:ℝ)
  have hDG := (native_fifo_host_gate_extract z hz).1
  have hrU := (hTune z hDG).2.1
  have hN : (64:ℝ)≤n := by exact_mod_cast hn
  have hR : 3≤R := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    linarith
  obtain ⟨hDL,hDU⟩ := native_tuned_mean_slack n z (by omega) hDG hκ
  have hDL' : 0≤D := by change 2/3*R≤D at hDL; linarith only [hR,hDL]
  have hDU' : D≤R := by change D≤3/4*R at hDU; linarith only [hR,hDU]
  have hQ2 := (native_integer_reference_rate_bounds R D r (by linarith) hDL' hDU'
    (Nat.cast_nonneg _) hrU).2.1
  rw [show R^2=(n:ℝ) from Real.sq_sqrt (Nat.cast_nonneg n)] at hQ2
  refine ⟨hr,hq,h1,?_⟩
  intro M hM
  obtain ⟨hMV,hTV⟩ := native_tf_reference_adjacency_mask r M hM q R hq h1 hR hrU hQ2 hLarge
  refine ⟨hMV,fun ε hε hHole=>?_⟩
  have hReal := eventTVBound_pushMass (hComp ε hε hHole) (nativeAdjacencyMaskProjection M)
  have he := eventTVBound_triangle hReal hTV
  intro A
  exact (he A).trans_eq (by unfold E' nativeVisibleMaskProjectionError R; ring)

#print axioms native_true_critical_deterministic_mask_conditional
end
end JSP960.CriticalQuery.FixedSample
