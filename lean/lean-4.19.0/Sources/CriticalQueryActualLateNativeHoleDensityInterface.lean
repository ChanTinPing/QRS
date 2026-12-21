module

public import CriticalQueryActualLateNativeResidualCalibration
public import CriticalQueryActualLateNativeDegreeEnergyCarrier
public import CriticalQueryActualLateNativeHostSpectralGate
public import CriticalQueryTrueResidualActualNativeHoleSize
public import CriticalQueryTrueResidualForestNativeDensityRMS
@[expose] public section

/-! Specialize the existing signed compression estimate to the physical
terminal host. No new quasirandomness hypothesis on a stopped hole. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization FIFO JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

set_option maxHeartbeats 1700000 in
theorem native_terminal_hole_density_interface (n : ℕ) (z : OriginalRank n)
    (K : Finset (Fin n)) (hn : 0<n) (hK : 0<K.card)
    (hS : nativeFIFOSpectralBad n z=false) :
    let G := terminalSampleHost n z
    let D := FixedRawHostWindow.mean G
    let U := nativeActualTerminalEnergy n z
    let L := √(nativeFIFOSpectralScale n)
    let C := ((univ : Finset (Fin n))\K).card
    |forestActualMeanDegree K G/(K.card:ℝ)-D/(n:ℝ)|≤
      (2*Real.sqrt ((C:ℝ)*U)+L*(C:ℝ))/(K.card:ℝ)^2 := by
  dsimp only
  let G := terminalSampleHost n z
  let H : Finset (Fin n) := univ
  let D := FixedRawHostWindow.mean G
  let L := √(nativeFIFOSpectralScale n)
  have hc : H.card=n := by simp [H]
  have hH : 0<(H.card:ℝ) := Nat.cast_pos.mpr (hc.symm ▸ hn)
  have hk : 0<(K.card:ℝ) := Nat.cast_pos.mpr hK
  have hC : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D :=
    forest_actual_mean_degree_eq H G hH
  have hOp := native_fifo_spectral_gate_extract z hS
  have hLsq : L^2=nativeFIFOSpectralScale n := Real.sq_sqrt (nativeFIFOSpectralScale_nonneg n)
  have hh := forest_signed_density_compression_rms H K (subset_univ K)
    (forestAdjMatrix G) (forest_adj_matrix_symm G) D L (Real.sqrt_nonneg _) hH hk hC
    (by rw [hLsq]; exact hOp)
  dsimp only at hh
  have hu : (∑ x∈H,(forestHostDegree H (forestAdjMatrix G) x-D)^2)=
      nativeActualTerminalEnergy n z := by
    unfold nativeActualTerminalEnergy
    change (∑ x,(forestHostDegree univ (forestAdjMatrix G) x-D)^2)=_
    simp_rw [←degreeReal_eq_forest_univ_degree]
    exact (Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))).symm
  have hm : (∑ x∈K,∑ y∈K,forestAdjMatrix G x y)/(K.card:ℝ)^2 =
      forestActualMeanDegree K G/(K.card:ℝ) := by
    change (∑ x∈K,forestHostDegree K (forestAdjMatrix G) x)/(K.card:ℝ)^2=_
    rw [forest_actual_mean_degree_eq K G hk]
    field_simp
    ring
  rw [hm,hc,hu] at hh
  exact hh

#print axioms native_terminal_hole_density_interface
end
end JSP960.CriticalQuery.FixedSample
