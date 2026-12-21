module

public import CriticalQueryActualLateNativeHoleRMSHost
public import CriticalQueryActualLateNativeGrowingHoleRMSGeometry
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization FIFO JSP960.BookJointSurvival.Timeline
open JSP960.TerminalDegreeAdaptive
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 2800000 in
theorem native_stopped_hole_variance_0795_raw_roster (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (z : OriginalRank n) (r : ℕ),
    let R := √(n:ℝ)
    let a := (159/200:ℝ)
    let G := terminalSampleHost n z
    let T := nativeDensityTunedHorizon n a
    (R≤(r:ℝ) ∧ (r:ℝ)≤2*R ∧ r≤n ∧
      |(r:ℝ)*nativeActualTerminalQ n z-1|≤R^(-1/3+nativeCriticalEnergyTolerance a)) →
    terminalHostDegreeBad n z=false → nativeFIFOSpectralBad n z=false →
    terminalHostSignedGramBad n (ε/192) z=false →
    (∀ x y,codegreeOff G x y≤(n:ℝ)^(1/2000:ℝ)) →
    nativeActualTerminalEnergy n z≤R^(3+nativeCriticalEnergyTolerance a/4) →
    ∀ (j : ℕ) (hr : r≤(univ : Finset (Fin n)).card), j≤T →
    ∀ w : Path (IntegerAction n×OrderedArrival n (Fin n)) j,
      0<(orderedTrueTape G n j (initCanonical univ r hr)).mass w →
      firstLateEmpty (nativeLateStart T) j (mapPath Prod.fst j w)=some j →
      let F := orderedForwardCursor G n j (initCanonical univ r hr) w
      let H := F.state.unseen
      let d := forestActualMeanDegree H G
      ∃ v : ℝ, 0≤v ∧ v≤ε*R^(2*(a-1)) ∧
        (∑ x∈H,(forestHostDegree H (forestAdjMatrix G) x-d)^2)≤(H.card:ℝ)*d^2*v := by
  have hP := (native_sqrt_negative_power_tendsto (-19/50) (by norm_num)).eventually
    (eventually_le_nhds (show (0:ℝ)<ε/960 by positivity))
  filter_upwards [native_hole_rms_host_ledger (ε/192),native_hole_rms_geometry_raw_roster,hP,
    eventually_ge_atTop (1:ℕ)] with n hL hGeo hP hn
  intro z r
  dsimp only
  intro hRaw hG hSpec hGram hCode hE j hr hj w hw hStop
  let R := √(n:ℝ)
  let a := (159/200:ℝ)
  let G := terminalSampleHost n z
  let F := orderedForwardCursor G n j (initCanonical univ r hr) w
  let H := F.state.unseen
  let P := F.state.processed
  let d := forestActualMeanDegree H G
  let D := FixedRawHostWindow.mean G
  have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hR : 0<R := Real.sqrt_pos.mpr hn0
  have hR1 : 1≤R := by
    have hh : (1:ℝ)≤n := by exact_mod_cast hn
    simpa only [R,Real.sqrt_one] using Real.sqrt_le_sqrt hh
  have hR2 : (Fintype.card (Fin n):ℝ)=R^2 := by rw [Fintype.card_fin,Real.sq_sqrt hn0.le]
  obtain ⟨Δ,B,hD,hΔ,hCg,hDiag,hOff,hB,hΔ',hEnergy⟩ := hL z hG hGram hCode hE
  obtain ⟨hHole,hH,hd,hLo,hHi⟩ := hGeo z r hRaw hG hSpec hE j hr hj w hw hStop
  change H=residualClosedHole G univ P at hHole
  change D/2≤d at hd
  change (n:ℝ)/2≤(H.card:ℝ) at hH
  change (P.card:ℝ)≤R^a at hHi
  change R^(397/500:ℝ)≤(P.card:ℝ) at hLo
  rw [hHole] at hH
  have hm := true_residual_relative_rms_0795 G P D
      (R^(201/100:ℝ)) ((ε/192)*R^2) (ε/192) R Δ B hR1 hR2 hD (by positivity)
      hΔ hCg (by positivity) (by positivity) hDiag hOff (by simpa using hH)
      (hHole ▸ hd) hLo
      (hHi.trans (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num [a])))
      le_rfl le_rfl hB hΔ' hEnergy
  let v := residualTrueHoleRelativeVariance G P
  change v≤96*((P.card:ℝ)/R)^2*(ε/192+5*R^(-19/50:ℝ)) at hm
  have hC : 96*(ε/192+5*R^(-19/50:ℝ))≤ε := by
    change R^(-19/50:ℝ)≤ε/960 at hP
    linarith only [hP]
  have hScale : ((P.card:ℝ)/R)^2≤R^(2*(a-1)) := by
    have hs : (P.card:ℝ)/R≤R^(a-1) := by
      rw [Real.rpow_sub hR,Real.rpow_one]
      exact div_le_div_of_nonneg_right hHi hR.le
    have hs' := pow_le_pow_left₀ (by positivity : 0≤(P.card:ℝ)/R) hs 2
    rw [←Real.rpow_mul_natCast hR.le] at hs'
    convert hs' using 2; ring
  have hv : v≤ε*R^(2*(a-1)) := calc
    _ ≤ 96*((P.card:ℝ)/R)^2*(ε/192+5*R^(-19/50:ℝ)) := hm
    _ = ((P.card:ℝ)/R)^2*(96*(ε/192+5*R^(-19/50:ℝ))) := by ring
    _ ≤ ((P.card:ℝ)/R)^2*ε := mul_le_mul_of_nonneg_left hC (sq_nonneg _)
    _ ≤ _ := by rw [mul_comm ε]; exact mul_le_mul_of_nonneg_right hScale hε.le
  have hh : v=(∑ x∈H,(((hostHits G x H).card:ℝ)-d)^2)/((H.card:ℝ)*d^2) := by
    unfold v residualTrueHoleRelativeVariance
    rw [←hHole]
  have hH0 : 0<(H.card:ℝ) := by
    have hhH : (n:ℝ)/2≤(H.card:ℝ) := by rw [hHole]; exact hH
    linarith only [hhH,hn0]
  have hd0 : 0<d := by linarith only [hd,hD,hR]
  refine ⟨v,by rw [hh]; positivity,hv,?_⟩
  have hpos : 0<(H.card:ℝ)*d^2 := by positivity
  have heq : (∑ x∈H,(((hostHits G x H).card:ℝ)-d)^2)=(H.card:ℝ)*d^2*v := by
    rw [hh]
    field_simp
  change (∑ x∈H,(forestHostDegree H (forestAdjMatrix G) x-d)^2)≤_
  simpa only [forestHostDegree,forest_adj_degree_card,hostHits] using heq.le

#print axioms native_stopped_hole_variance_0795_raw_roster
end
end JSP960.CriticalQuery.FixedSample

