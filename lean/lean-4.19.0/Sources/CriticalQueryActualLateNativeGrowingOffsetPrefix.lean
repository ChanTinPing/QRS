module

public import CriticalQueryActualLateNativeGrowingOffsetCorridor
@[expose] public section

/-! The full exact-prefix/empty-queue stitch is uniform for quantified growing offsets.
Only the averaged true-hole comparison remains as an input in this endpoint. -/

namespace JSP960.CriticalQuery.FixedSample
open Finset Filter JSP960.TerminalDegreeAdaptive
open scoped Topology
noncomputable section

set_option maxHeartbeats 1500000 in
theorem native_critical_adjacency_at_growing_density_tuned_size_given_hole
    (a : ℝ) (t : ℕ→ℝ) (ha : (3/4:ℝ)≤a) (ha' : a<4/5)
    (ht : ∀ᶠ n : ℕ in atTop, |t n|≤(√(n:ℝ))^(nativeCriticalEnergyTolerance a/2)) :
    ∃ η ξ : ℝ,∃ E : ℕ→ℝ,η=nativeCriticalEnergyTolerance a ∧ 0<η ∧ 0<ξ ∧ Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n,
      nativeFIFOHostBad n (nativeFIFOCap n ξ) z=false →
      ∀ d : Fin n,
      let G := terminalSampleHost n z
      let D := FixedRawHostWindow.mean G
      let q := D/((n:ℝ)-1)
      let R := √(n:ℝ)
      let r := nativeDensityTunedSize n z (t n)
      let T := nativeDensityTunedHorizon n a
      (euclid (fun x=>degreeReal G x-D))^2≤R^(3+η/4) →
      ∃ hr : r≤(univ : Finset (Fin n)).card,∃ hq : 0<q,∃ h1 : q<1,
      ∀ ε : ℝ,0≤ε →
      nativeActualStopHoleTV G (initCanonical univ r hr) n (nativeLateStart T) T d q hq h1≤ε →
      EventTVBound (nativeHostHoleLabelledLaw G univ r hr d).mass
        (nativeERResidualOrdinalLaw r q hq h1).mass (ε+E n) := by
  obtain ⟨η,ξ,E,hηe,hη,hξ,hE,hNative⟩ := native_true_critical_whole_labelled_adjacency_conditional a ha ha'
  refine ⟨η,ξ,E,hηe,hη,hξ,hE,?_⟩
  have hηU : η<2/3 := by
    rw [hηe]
    unfold nativeCriticalEnergyTolerance
    exact (min_le_left _ _).trans_lt (by norm_num)
  have ht' : ∀ᶠ n : ℕ in atTop, |t n|≤(√(n:ℝ))^(η/2) := by rwa [hηe]
  filter_upwards [hNative,native_density_tuned_window_growing_offset t η hη hηU ht',
    native_tuned_horizon_eventually a (by linarith)] with n hNative hTune hT
  intro z hG d
  dsimp only
  intro hEnergy
  let r := nativeDensityTunedSize n z (t n)
  let T := nativeDensityTunedHorizon n a
  have hDegree := (native_fifo_host_gate_extract z hG).1
  obtain ⟨hrL,hrU,hr,hWin⟩ := hTune z hDegree
  have hr' : r≤(univ : Finset (Fin n)).card := by simpa only [Finset.card_univ,Fintype.card_fin] using hr
  have hR0 : (0:ℝ)<√(n:ℝ) := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast d.isLt.pos
  have hr0 : 0<r := by
    have hh : (0:ℝ)<r := hR0.trans_le hrL
    exact_mod_cast hh
  let dR : Fin r := ⟨0,hr0⟩
  exact ⟨hr',hNative z hG r T hr' d dR hrL hrU hT.1 hT.2 hWin hEnergy⟩

#print axioms native_critical_adjacency_at_growing_density_tuned_size_given_hole
end
end JSP960.CriticalQuery.FixedSample

