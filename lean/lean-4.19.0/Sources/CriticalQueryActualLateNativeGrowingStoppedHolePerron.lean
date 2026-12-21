module

public import CriticalQueryActualLateNativeStoppedHolePerron
public import CriticalQueryActualLateNativeGrowingStoppedHoleDensity
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization FIFO JSP960.BookJointSurvival.Timeline
open JSP960.TerminalDegreeAdaptive
open scoped Topology
noncomputable section

set_option maxHeartbeats 2400000 in
theorem native_stopped_hole_perron_raw_roster
    (a ε M : ℝ) (ha : (3/4:ℝ)≤a) (ha' : a<4/5) (hε : 0<ε) (hM : 0≤M) :
    ∀ᶠ n : ℕ in atTop, ∀ (z : OriginalRank n) (r : ℕ),
    let R := √(n:ℝ)
    let G := terminalSampleHost n z
    let T := nativeDensityTunedHorizon n a
    let q := nativeActualTerminalQ n z
    (R≤(r:ℝ) ∧ (r:ℝ)≤2*R ∧ r≤n ∧ |(r:ℝ)*q-1|≤R^(-1/3+nativeCriticalEnergyTolerance a)) →
    terminalHostDegreeBad n z=false → nativeFIFOSpectralBad n z=false →
    nativeActualTerminalEnergy n z≤R^(3+nativeCriticalEnergyTolerance a/4) →
    ∀ (j : ℕ) (hr : r≤(univ : Finset (Fin n)).card), j≤T →
    ∀ w : Path (IntegerAction n×OrderedArrival n (Fin n)) j,
      0<(orderedTrueTape G n j (initCanonical univ r hr)).mass w →
      firstLateEmpty (nativeLateStart T) j (mapPath Prod.fst j w)=some j →
      let F := orderedForwardCursor G n j (initCanonical univ r hr) w
      let H := F.state.unseen
      let d := forestActualMeanDegree H G
      ∀ lam v : ℝ, 0≤v → v≤M*R^(2*(a-1)) → d≤lam → lam≤d*(1+2*v) →
      |(F.quota:ℝ)*lam/(H.card:ℝ)-(F.quota:ℝ)*q|≤ε*R^(a-1) ∧
      R^(a-1)/128≤1-(F.quota:ℝ)*lam/(H.card:ℝ) ∧
      1-(F.quota:ℝ)*lam/(H.card:ℝ)≤(9/2)*R^(a-1) := by
  let δ := min (ε/3) (1/8192)
  have hδ : 0<δ := lt_min (by positivity) (by norm_num)
  have hδU : δ≤1/8192 := min_le_right _ _
  have hδe : δ≤ε/3 := min_le_left _ _
  have hc := native_sqrt_negative_power_tendsto (a-1) (by linarith)
  have ev := hc.eventually (eventually_le_nhds (show (0:ℝ)<1/6 by norm_num))
  have ev' := hc.eventually (eventually_le_nhds (show (0:ℝ)<δ/(8*(M+1)) by positivity))
  filter_upwards [native_stopped_hole_density_raw_roster a δ ha ha' hδ,ev,ev',
    eventually_ge_atTop (1:ℕ)] with n hDensity huU hvSmall hn
  intro z r
  dsimp only
  intro hRaw hG hSpec hEnergy j hr hj w hw hStop lam v hv hvU hl hu
  let R := √(n:ℝ)
  let G := terminalSampleHost n z
  let F := orderedForwardCursor G n j (initCanonical univ r hr) w
  let H := F.state.unseen
  let p := nativeActualTerminalQ n z
  obtain ⟨_,hH,hL,hU,hD⟩ := hDensity z r hRaw hG hSpec hEnergy j hr hj w hw hStop
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hH0 : 0<(H.card:ℝ) := by
    change (n:ℝ)/2≤(H.card:ℝ) at hH
    linarith only [hH,hn0]
  have hR := Real.sqrt_pos.mpr hn0
  have hv' : v≤δ*R^(a-1)/8 := by
    have he : R^(2*(a-1))=R^(a-1)*R^(a-1) := by
      rw [←Real.rpow_add hR]
      congr 1
      ring
    change v≤M*R^(2*(a-1)) at hvU
    rw [he] at hvU
    have hs : (M+1)*R^(a-1)≤δ/8 := by
      rw [mul_comm]
      apply (le_div_iff₀ (show 0<M+1 by positivity)).mp
      calc
        R^(a-1)≤δ/(8*(M+1)) := hvSmall
        _ = (δ/8)/(M+1) := by rw [div_div]
    have hS := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hR.le (a-1))
    nlinarith only [hvU,hS,sq_nonneg (R^(a-1))]
  obtain ⟨hE,hLL,hUU⟩ := native_physical_perron_margin (u:=R^(a-1)) (s:=(F.quota:ℝ))
    (p:=p) (n:=(H.card:ℝ)) (Real.rpow_pos_of_pos hR _) huU (Nat.cast_nonneg _)
    hH0 hδ hδU hL hU hD ⟨hl,hu⟩ hv hv'
  refine ⟨hE.trans ?_,hLL,hUU⟩
  have hn := mul_le_mul_of_nonneg_right hδe (Real.rpow_nonneg hR.le (a-1))
  linarith only [hn]

#print axioms native_physical_perron_margin
#print axioms native_stopped_hole_perron_raw_roster
end
end JSP960.CriticalQuery.FixedSample

