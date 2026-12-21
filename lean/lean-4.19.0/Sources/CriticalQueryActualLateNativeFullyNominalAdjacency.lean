module

public import CriticalQueryActualLateNativeNominalDensityTV
public import CriticalQueryActualLateNativePhaseCoordinate
@[expose] public section

/-! Separates the degree-center tolerances for the critical coordinate
and for replacing the whole TF reference's activity. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

theorem native_critical_coordinate_density_shift (n r : ℕ) (D D₀ : ℝ)
    (hn : 4≤n) (hr : (r:ℝ)≤2*√(n:ℝ)) :
    let R := √(n:ℝ)
    let p := D/((n:ℝ)-1)
    let q := D₀/((n:ℝ)-1)
    |((r:ℝ)*p-1)*R^(1/3:ℝ)-((r:ℝ)*q-1)*R^(1/3:ℝ)|≤4*|D-D₀|/(n:ℝ)^(1/3:ℝ) := by
  let N := (n:ℝ)
  let R := √N
  let p := D/(N-1)
  let q := D₀/(N-1)
  have hN : (4:ℝ)≤N := by change (4:ℝ)≤(n:ℝ); exact_mod_cast hn
  have hN0 : 0<N := by linarith
  have hN1 : 0<N-1 := by linarith
  have hR0 : 0<R := Real.sqrt_pos.mpr hN0
  have hR2 : R^2=N := Real.sq_sqrt hN0.le
  have hr' : (r:ℝ)/(N-1)≤4/R := by
    have h := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) r) (half_pos hN0) (show N/2≤N-1 by linarith)
    have h' := div_le_div_of_nonneg_right hr (half_pos hN0).le
    apply h.trans (h'.trans_eq ?_)
    rw [←hR2]
    field_simp [hR0.ne']; ring
  change |((r:ℝ)*p-1)*R^(1/3:ℝ)-((r:ℝ)*q-1)*R^(1/3:ℝ)|≤_
  rw [show ((r:ℝ)*p-1)*R^(1/3:ℝ)-((r:ℝ)*q-1)*R^(1/3:ℝ)=
      ((r:ℝ)/(N-1))*(D-D₀)*R^(1/3:ℝ) by unfold p q; ring]
  rw [abs_mul,abs_mul,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hN1.le),
    abs_of_nonneg (Real.rpow_nonneg hR0.le _)]
  have hd := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hr' (abs_nonneg (D-D₀))) (Real.rpow_nonneg hR0.le (1/3:ℝ))
  apply hd.trans_eq
  have hh : R^(1/3:ℝ)/R=1/(n:ℝ)^(1/3:ℝ) := by
    calc
      _ = R^(1/3:ℝ)/R^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by
        rw [←Real.rpow_sub hR0,show (1/3:ℝ)-1=-(2/3) by norm_num,Real.rpow_neg hR0.le]
        unfold R N
        rw [native_sqrt_power_to_population]
        norm_num
  calc
    _ = 4*|D-D₀| *(R^(1/3:ℝ)/R) := by ring
    _ = _ := by rw [hh]; ring

theorem native_nominal_veto_large_eventually :
    ∀ᶠ n : ℕ in atTop,3072/√(n:ℝ)≤Real.exp (-128)/2 := by
  have h := eventual_const_rpow_absorption (c:=6144*Real.exp 128) (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n h hn
  simp only [Real.rpow_zero,mul_one,←Real.sqrt_eq_rpow] at h
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have hR : 0<√(n:ℝ) := Real.sqrt_pos.mpr hN
  apply (div_le_iff₀ hR).mpr
  have he := mul_le_mul_of_nonneg_left h (Real.exp_pos (-128)).le
  rw [←mul_assoc,mul_comm (Real.exp (-128)) 6144,mul_assoc,←Real.exp_add] at he
  norm_num at he
  linarith

set_option maxHeartbeats 2200000 in
theorem native_critical_adjacency_at_fully_nominal_parameters
    (a t : ℝ) (ha : (3/4:ℝ)≤a) (ha' : a<4/5) :
    ∃ η ξ : ℝ,∃ E : ℕ→ℝ,η=nativeCriticalEnergyTolerance a ∧ 0<η ∧ 0<ξ ∧ Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n,
      nativeFIFOHostBad n (nativeFIFOCap n ξ) z=false →
      ∀ d : Fin n,
      let G := terminalSampleHost n z
      let D := FixedRawHostWindow.mean G
      let q := D/((n:ℝ)-1)
      let R := √(n:ℝ)
      let r := nativeNominalCriticalSize n t
      let T := nativeDensityTunedHorizon n a
      |D-nativeDegreeScale n|≤R^(2/3+η/2) →
      (euclid (fun x=>degreeReal G x-D))^2≤R^(3+η/4) →
      ∃ hr : r≤(univ : Finset (Fin n)).card,∃ hq : 0<q,∃ h1 : q<1,
      ∃ hq₀ : 0<nativeNominalQ n,∃ h1₀ : nativeNominalQ n<1,
      ∀ ε : ℝ,0≤ε →
      nativeActualStopHoleTV G (initCanonical univ r hr) n (nativeLateStart T) T d q hq h1≤ε →
      EventTVBound (nativeHostHoleLabelledLaw G univ r hr d).mass
        (nativeERResidualOrdinalLaw r (nativeNominalQ n) hq₀ h1₀).mass
        (ε+E n+32*Real.exp 128*|D-nativeDegreeScale n|/(n:ℝ)^(1/4:ℝ)) := by
  obtain ⟨η,ξ,E,hEq,hη,hξ,hE,hNative⟩ := native_critical_adjacency_at_deterministic_nominal_size a t ha ha'
  refine ⟨η,ξ,E,hEq,hη,hξ,hE,?_⟩
  filter_upwards [hNative,native_nominal_size_in_critical_corridor t η hη,native_nominal_veto_large_eventually,
    eventually_ge_atTop (64:ℕ),terminal_host_degree_radius_small (1/32) (by norm_num)] with n hNative hSize hLarge hn hκ
  intro z hz d
  dsimp only
  intro hD hx
  obtain ⟨hr,hq,h1,hMain⟩ := hNative z hz d hD hx
  let r := nativeNominalCriticalSize n t
  let R := √(n:ℝ)
  let D := FixedRawHostWindow.mean (terminalSampleHost n z)
  have hN : (64:ℝ)≤n := by exact_mod_cast hn
  have hR : 3≤R := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]; linarith
  obtain ⟨_,hDU⟩ := native_tuned_mean_slack n z (by omega) (native_fifo_host_gate_extract z hz).1 hκ
  have hDU' : D≤R := by
    change D≤(3/4:ℝ)*R at hDU
    linarith only [hDU,hR]
  have hDpos : 0≤D := by
    have h := (le_div_iff₀ (show (0:ℝ)<(n:ℝ)-1 by linarith)).mp hq.le
    simpa only [zero_mul] using h
  have hpU := (native_integer_reference_rate_bounds R D r (by linarith) hDpos hDU' (Nat.cast_nonneg _) hSize.2.1).2.1
  rw [show R^2=(n:ℝ) from Real.sq_sqrt (Nat.cast_nonneg n)] at hpU
  obtain ⟨hq₀,h1₀,hDensity⟩ := native_tf_host_to_nominal_density_tv n r D hn hSize.2.1 hq h1 hpU hLarge
  refine ⟨hr,hq,h1,hq₀,h1₀,fun ε hε hHole=>?_⟩
  exact eventTVBound_triangle (hMain ε hε hHole) hDensity

#print axioms native_critical_coordinate_density_shift
#print axioms native_critical_adjacency_at_fully_nominal_parameters
end
end JSP960.CriticalQuery.FixedSample
