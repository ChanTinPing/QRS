module

public import CriticalQuerySupercriticalSupportAsymptotic
public import CriticalQueryActualLateNativeCriticalGrowingJointObserver
@[expose] public section

/-! At any fixed calibrated sampled mean degree greater than four, the
true conditional adjacency and same-density triangle-free ER become
asymptotically singular. No claim is made for annealed graphs without
observing the host. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Reference FIFO
open JSP960.TerminalDegreeAdaptive JSP960.CodegreeMomentAssembly JSP960.RemovalProcess
open scoped Classical Topology
noncomputable section

def nativeFixedSupercriticalSampleSize (n : ℕ) (z : OriginalRank n) (c : ℝ) : ℕ :=
  ⌊c/nativeActualTerminalQ n z⌋₊

set_option maxHeartbeats 4200000 in
theorem native_0795_actual_fixed_supercritical_support_separation
    (c ε : ℝ) (hc : 4<c) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n,terminalHostDegreeBad n z=false →
      ∀ d : Fin n,
      let G := terminalSampleHost n z
      let q := nativeActualTerminalQ n z
      let k := nativeFixedSupercriticalSampleSize n z c
      ∃ hk : k≤(univ : Finset (Fin n)).card,∃ hq : 0<q,∃ h1 : q<1,
        1-ε≤halfMassL1 (nativeHostHoleLabelledLaw G univ k hk d)
          (nativeERResidualLabelledLaw k q hq h1) := by
  let a := (4+c)/2
  have ha : 4<a := by unfold a; linarith only [hc]
  have hac : a<c := by unfold a; linarith only [hc]
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp
    (native_queried_supercritical_uniform_support_separation a c ε ha hac.le hε)
  have hR : Tendsto (fun n : ℕ=>√(n:ℝ)) atTop atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).comp tendsto_natCast_atTop_atTop
  have hc0 : 0<c := by linarith only [hc]
  filter_upwards [native_terminal_critical_q_corridor,
    hR.eventually (eventually_ge_atTop (max (max (k₀:ℝ) (2*c)) (max 4 (2/(c-a)))))]
    with n hCorr hRbig
  intro z hz d G q k
  let R := √(n:ℝ)
  have hR₀ : 4≤R := (le_max_left _ _).trans ((le_max_right _ _).trans hRbig)
  have hRpos : 0<R := by linarith only [hR₀]
  have hR2 : R^2=(n:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hRk : (k₀:ℝ)≤R := (le_max_left _ _).trans ((le_max_left _ _).trans hRbig)
  have hRc : 2*c≤R := (le_max_right _ _).trans ((le_max_left _ _).trans hRbig)
  have hRa : 2/(c-a)≤R := (le_max_right _ _).trans ((le_max_right _ _).trans hRbig)
  obtain ⟨hqL,hqU⟩ := hCorr z hz
  change 1/(2*R)≤q at hqL
  change q≤2/R at hqU
  have hq0 : 0<q := (div_pos (by norm_num) (by positivity) : 0<1/(2*R)).trans_le hqL
  have hq1 : q<1 := hqU.trans_lt ((div_lt_iff₀ hRpos).mpr (by linarith only [hR₀]))
  have hqSmall : q≤c-a := hqU.trans ((div_le_iff₀ hRpos).mpr (by
    have hh := (div_le_iff₀ (sub_pos.mpr hac)).mp hRa
    simpa only [mul_comm] using hh))
  have hkUp : (k:ℝ)≤c/q := Nat.floor_le (div_nonneg hc0.le hq0.le)
  have hkLo : c/q<(k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk0 : 0≤(k:ℝ) := Nat.cast_nonneg _
  have hCQ : 2*R≤c/q := by
    refine (le_div_iff₀ hq0).mpr ?_
    have h := (le_div_iff₀ hRpos).mp hqU
    nlinarith only [h,hc]
  have hkL : R≤(k:ℝ) := by linarith only [hkLo,hCQ,hR₀]
  have hkU : (k:ℝ)≤2*c*R := hkUp.trans ((div_le_iff₀ hq0).mpr (by
    have hh := (div_le_iff₀ (show 0<2*R by positivity)).mp hqL
    nlinarith only [mul_le_mul_of_nonneg_left hh hc0.le]))
  have hkN : k≤n := by
    have hh : 2*c*R≤(n:ℝ) := by
      rw [←hR2]
      nlinarith only [mul_le_mul_of_nonneg_right hRc hRpos.le]
    exact_mod_cast hkU.trans hh
  have hnK : n≤k^2 := by
    exact_mod_cast (show (n:ℝ)≤(k:ℝ)^2 from hR2.symm.le.trans (pow_le_pow_left₀ hRpos.le hkL 2))
  have hkK : k₀≤k := by exact_mod_cast hRk.trans hkL
  have hqa : a≤(k:ℝ)*q := by
    have hh := (div_lt_iff₀ hq0).mp hkLo
    nlinarith only [hh,hqSmall]
  have hqb : (k:ℝ)*q≤c := (le_div_iff₀ hq0).mp hkUp
  exact ⟨by simpa only [card_univ,Fintype.card_fin] using hkN,hq0,hq1,
    hk₀ k hkK n hnK G d hkN q hq0 hq1 hqa hqb⟩

#print axioms native_0795_actual_fixed_supercritical_support_separation
end
end JSP960.CriticalQuery.FixedSample

