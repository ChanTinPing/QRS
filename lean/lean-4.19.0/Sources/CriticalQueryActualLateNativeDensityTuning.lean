module

public import CriticalQueryActualLateNativeCriticalAdjacency
@[expose] public section

/-! Genuine phase tuning. The critical r here is selected using the
observed actual terminal degree mean D; no unproved deterministic
centering at sqrt(2N) is built into the statement. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

def nativeDensityTunedSize (n : ℕ) (z : OriginalRank n) (t : ℝ) : ℕ :=
  ⌊((n:ℝ)-1)/FixedRawHostWindow.mean (terminalSampleHost n z)
      +t*(√(n:ℝ))^(2/3:ℝ)⌋₊

def nativeDensityTunedHorizon (n : ℕ) (a : ℝ) : ℕ := ⌊(√(n:ℝ))^a⌋₊

theorem native_tuned_mean_slack (n : ℕ) (z : OriginalRank n) (hn : 0<n)
    (hG : terminalHostDegreeBad n z=false) (hκ : terminalHostDegreeRadius n≤1/32) :
    let R := √(n:ℝ)
    let D := FixedRawHostWindow.mean (terminalSampleHost n z)
    (2/3:ℝ)*R≤D ∧ D≤(3/4:ℝ)*R := by
  let R := √(n:ℝ)
  let S := nativeDegreeScale n
  let κ := terminalHostDegreeRadius n
  let D := FixedRawHostWindow.mean (terminalSampleHost n z)
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hR0 : 0<R := Real.sqrt_pos.mpr hn0
  have hS0 : 0≤S := Real.sqrt_nonneg _
  have hR2 : R^2=(n:ℝ) := Real.sq_sqrt hn0.le
  have hS2 : S^2=(n:ℝ)/2 := Real.sq_sqrt (by positivity)
  obtain ⟨hLo,hHi,_⟩ := terminal_host_degree_gate_extract hn z hG (hκ.trans (by norm_num))
  have h1 : (2/3:ℝ)*R≤(31/32:ℝ)*S := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,hR2,hS2]
    nlinarith only [hn0]
  have h2 : (33/32:ℝ)*S≤(3/4:ℝ)*R := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,hR2,hS2]
    nlinarith only [hn0]
  exact ⟨h1.trans ((mul_le_mul_of_nonneg_right (show 31/32≤1-κ by linarith) hS0).trans hLo),
    hHi.trans ((mul_le_mul_of_nonneg_right (show 1+κ≤33/32 by linarith) hS0).trans h2)⟩

set_option linter.unnecessarySeqFocus false in
set_option maxHeartbeats 1900000 in
theorem native_density_tuned_window_eventually
    (t η : ℝ) (hη : 0<η) :
    ∀ᶠ n : ℕ in atTop, ∀ z : OriginalRank n,terminalHostDegreeBad n z=false →
      let R := √(n:ℝ)
      let D := FixedRawHostWindow.mean (terminalSampleHost n z)
      let q := D/((n:ℝ)-1)
      let r := nativeDensityTunedSize n z t
      R≤(r:ℝ) ∧ (r:ℝ)≤2*R ∧ r≤n ∧ |(r:ℝ)*q-1|≤R^(-1/3+η) := by
  have ht := eventual_const_rpow_absorption (c:=8*|t|) (show (1/3:ℝ)<1/2 by norm_num)
  have hErr := eventual_const_rpow_absorption (c:=2*(|t|+1)) (show 0<η/2 by positivity)
  filter_upwards [ht,hErr,eventually_ge_atTop (256:ℕ),terminal_host_degree_radius_small (1/32) (by norm_num)] with
    n ht hErr hn hκ
  intro z hz
  dsimp only
  let R := √(n:ℝ)
  let D := FixedRawHostWindow.mean (terminalSampleHost n z)
  let q := D/((n:ℝ)-1)
  let M := ((n:ℝ)-1)/D
  let w := t*R^(2/3:ℝ)
  let r := nativeDensityTunedSize n z t
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hN : (256:ℝ)≤n := by exact_mod_cast hn
  have hR0 : 0<R := Real.sqrt_pos.mpr hn0
  have hR : 16≤R := by
    have h := Real.sqrt_le_sqrt hN
    have h256 : √(256:ℝ)=16 := by convert Real.sqrt_sq (show 0≤(16:ℝ) by norm_num) using 1; norm_num
    rwa [h256] at h
  have hR1 : 1≤R := by linarith
  have hR2 : R^2=(n:ℝ) := Real.sq_sqrt hn0.le
  obtain ⟨hDL,hDU⟩ := native_tuned_mean_slack n z (by omega) hz hκ
  change (2/3:ℝ)*R≤D at hDL
  change D≤(3/4:ℝ)*R at hDU
  have hD0 : 0<D := (by positivity : 0<(2/3:ℝ)*R).trans_le hDL
  have hMlo : (5/4:ℝ)*R≤M := by
    unfold M
    apply (le_div_iff₀ hD0).mpr
    have hh := mul_le_mul_of_nonneg_left hDU (show 0≤(5/4:ℝ)*R by positivity)
    have hR' : 16≤R^2 := by nlinarith only [hR,sq_nonneg (R-16)]
    nlinarith only [hh,hR2,hR']
  have hMup : M≤(3/2:ℝ)*R := by
    unfold M
    apply (div_le_iff₀ hD0).mpr
    have hh := mul_le_mul_of_nonneg_left hDL (show 0≤(3/2:ℝ)*R by positivity)
    linarith only [hh,hR2]
  have hw : |w|≤R/8 := by
    unfold w
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hR0.le _),native_sqrt_power_to_population]
    change abs t * (n:ℝ)^((2/3:ℝ)/2)≤√(n:ℝ)/8
    rw [Real.sqrt_eq_rpow,show (2/3:ℝ)/2=1/3 by norm_num]
    nlinarith only [ht]
  have hx : 0≤M+w := by have hv := (abs_le.mp hw).1; linarith only [hMlo,hv,hR]
  have hl : (r:ℝ)≤M+w := Nat.floor_le hx
  have hu : M+w<(r:ℝ)+1 := Nat.lt_floor_add_one _
  obtain ⟨hwlo,hwhi⟩ := abs_le.mp hw
  have hrL : R≤(r:ℝ) := by linarith only [hMlo,hwlo,hu,hR]
  have hrU : (r:ℝ)≤2*R := by linarith only [hMup,hwhi,hl,hR]
  have hrN : r≤n := by
    have h : 2*R≤(n:ℝ) := by nlinarith only [hR2,mul_le_mul_of_nonneg_right (show 2≤R by linarith) hR0.le]
    exact_mod_cast hrU.trans h
  have hq0 : 0<q := div_pos hD0 (sub_pos.mpr hn1)
  have hDU' : D≤R := by linarith
  have hqU := (native_integer_reference_rate_bounds R D r (by linarith) hD0.le hDU' (Nat.cast_nonneg _) hrU).2.1
  rw [hR2] at hqU
  have hqM : q*M=1 := by unfold q M; field_simp [hD0.ne',sub_ne_zero.mpr hn1.ne']
  have hDiff : |(r:ℝ)-M|≤abs t *R^(2/3:ℝ)+1 := by
    have h0 : |w|=abs t *R^(2/3:ℝ) := by unfold w; rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hR0.le _)]
    obtain ⟨hA,hB⟩ := abs_le.mp (show |w|≤abs t *R^(2/3:ℝ) from h0.le)
    exact abs_le.mpr ⟨by linarith only [hu,hA],by linarith only [hl,hB]⟩
  have hErr1 : 2*(|t|+1)≤R^η := by rw [native_sqrt_power_to_population]; simpa only [Real.rpow_zero,mul_one] using hErr
  have hOne : 1≤R^(2/3:ℝ) := Real.one_le_rpow hR1 (by norm_num)
  have hFinal : |(r:ℝ)*q-1|≤R^(-1/3+η) := by
    have h := mul_le_mul hqU hDiff (abs_nonneg _) (by positivity : 0≤2/R)
    have h' := mul_le_mul_of_nonneg_left (show abs t *R^(2/3:ℝ)+1≤(|t|+1)*R^(2/3:ℝ) by nlinarith only [hOne])
      (show 0≤2/R by positivity)
    have hE := h.trans h'
    have hS : (2/R)*((|t|+1)*R^(2/3:ℝ))≤R^(-1/3+η) := by
      have hh := mul_le_mul_of_nonneg_right hErr1 (show 0≤R^(2/3:ℝ)/R by positivity)
      have he : R^η*(R^(2/3:ℝ)/R)=R^(-1/3+η) := by
        rw [show -1/3+η=(η+2/3)-1 by ring,Real.rpow_sub hR0,Real.rpow_one,Real.rpow_add hR0]
        ring
      rw [he] at hh
      exact (le_of_eq (by ring)).trans hh
    rw [show (r:ℝ)*q-1=q*((r:ℝ)-M) by nlinarith only [hqM],abs_mul,abs_of_pos hq0]
    exact hE.trans hS
  exact ⟨hrL,hrU,hrN,hFinal⟩

theorem native_tuned_horizon_eventually (a : ℝ) (ha : 0<a) :
    ∀ᶠ n : ℕ in atTop,
    let R := √(n:ℝ)
    let T := nativeDensityTunedHorizon n a
    R^a/2≤(T:ℝ) ∧ (T:ℝ)≤R^a := by
  have h := eventual_const_rpow_absorption (c:=2) (show 0<a/2 by positivity)
  filter_upwards [h] with n hn
  dsimp only
  let R := √(n:ℝ)
  let T := nativeDensityTunedHorizon n a
  have hh : 2≤R^a := by rw [native_sqrt_power_to_population]; simpa only [Real.rpow_zero,mul_one] using hn
  have hT : R^a<(T:ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨by linarith, Nat.floor_le (Real.rpow_nonneg (Real.sqrt_nonneg _) _)⟩

#print axioms native_density_tuned_window_eventually
#print axioms native_tuned_horizon_eventually
end
end JSP960.CriticalQuery.FixedSample
