module

public import CriticalQueryActualLateNativeNominalCalibration
@[expose] public section

/-! Deterministic sample size in a nominal critical window. This is not
the density-adaptive theorem: an explicit host mean discrepancy enters. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

def nativeNominalCriticalSize (n : ℕ) (t : ℝ) : ℕ :=
  ⌊2*nativeDegreeScale n+t*(√(n:ℝ))^(2/3:ℝ)⌋₊

set_option maxHeartbeats 1400000 in
theorem native_nominal_size_in_critical_corridor
    (t η : ℝ) (hη : 0<η) :
    ∀ᶠ n : ℕ in atTop,
      let R := √(n:ℝ)
      let r := nativeNominalCriticalSize n t
      R≤(r:ℝ) ∧ (r:ℝ)≤2*R ∧ r≤n ∧
        |(r:ℝ)*(nativeDegreeScale n/((n:ℝ)-1))-1|≤R^(-1/3+η/2) := by
  have hT := eventual_const_rpow_absorption (c:=8*|t|) (show (1/3:ℝ)<1/2 by norm_num)
  have hA := eventual_const_rpow_absorption (c:=2*(|t|+2)) (show 0<η/4 by positivity)
  filter_upwards [hT,hA,eventually_ge_atTop (256:ℕ)] with n hT hA hn
  dsimp only
  let N := (n:ℝ)
  let R := √N
  let S := nativeDegreeScale n
  let r := nativeNominalCriticalSize n t
  let w := t*R^(2/3:ℝ)
  have hN : (256:ℝ)≤N := by change (256:ℝ)≤(n:ℝ); exact_mod_cast hn
  have hN0 : 0<N := by linarith
  have hR0 : 0<R := Real.sqrt_pos.mpr hN0
  have hR2 : R^2=N := Real.sq_sqrt hN0.le
  have hS0 : 0≤S := Real.sqrt_nonneg _
  have hS2 : S^2=N/2 := Real.sq_sqrt (by positivity)
  have hR16 : 16≤R := by
    apply (sq_le_sq₀ (by norm_num) hR0.le).mp
    rw [hR2]
    norm_num
    exact hN
  have hR1 : 1≤R := by linarith
  have hL : (5/4:ℝ)*R≤2*S := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,hR2,hS2]
    linarith
  have hU : 2*S≤(3/2:ℝ)*R := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,hR2,hS2]
    linarith
  have hw : |w|≤R/8 := by
    unfold w
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hR0.le _),native_sqrt_power_to_population]
    change |t| *(n:ℝ)^((2/3:ℝ)/2)≤√(n:ℝ)/8
    rw [Real.sqrt_eq_rpow,show (2/3:ℝ)/2=1/3 by norm_num]
    linarith only [hT]
  obtain ⟨hwL,hwU⟩ := abs_le.mp hw
  have hArg : 0≤2*S+w := by linarith only [hL,hwL,hR0]
  have hrL : (r:ℝ)≤2*S+w := Nat.floor_le hArg
  have hrU : 2*S+w<(r:ℝ)+1 := Nat.lt_floor_add_one _
  have hrLo : R≤(r:ℝ) := by linarith only [hrU,hL,hwL,hR16]
  have hrHi : (r:ℝ)≤2*R := by linarith only [hrL,hU,hwU,hR0]
  have hrN : r≤n := by
    have h : 2*R≤N := by nlinarith only [hR2,mul_le_mul_of_nonneg_right (show 2≤R by linarith) hR0.le]
    have hn' : (r:ℝ)≤(n:ℝ) := hrHi.trans h
    exact_mod_cast hn'
  refine ⟨hrLo,hrHi,hrN,?_⟩
  have hW : |w|=|t| *R^(2/3:ℝ) := by unfold w; rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hR0.le _)]
  obtain ⟨hbL,hbU⟩ := abs_le.mp (le_of_eq hW)
  have hBias : |(r:ℝ)-2*S|≤|t| *R^(2/3:ℝ)+1 := abs_le.mpr ⟨by linarith only [hrU,hbL],by linarith only [hrL,hbU]⟩
  have hN1 : 0<N-1 := by linarith
  have hRate : S/(N-1)≤2/R := by
    apply (div_le_div_iff₀ hN1 hR0).mpr
    have h := mul_le_mul_of_nonneg_right (show S≤R by linarith only [hU,hR0]) hR0.le
    nlinarith only [h,hN,hR2]
  have hF : 1/(N-1)≤2/R := by
    apply (div_le_div_iff₀ hN1 hR0).mpr
    nlinarith only [hR2,hR16,sq_nonneg (R-2)]
  have hK : 2*(|t|+2)≤R^(η/2) := by
    rw [native_sqrt_power_to_population]
    simpa only [Real.rpow_zero,mul_one,show (η/2)/2=η/4 by ring] using hA
  let Q := S/(N-1)
  have hQ : 0≤Q := div_nonneg hS0 hN1.le
  have hI : (r:ℝ)*Q-1=((r:ℝ)-2*S)*Q+1/(N-1) := by
    unfold Q
    field_simp [hN1.ne']
    nlinarith only [hS2]
  change |(r:ℝ)*Q-1|≤_
  rw [hI]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hQ,abs_of_nonneg (by positivity : 0≤(1:ℝ)/(N-1))]
  have hOne : 1≤R^(2/3:ℝ) := Real.one_le_rpow hR1 (by norm_num)
  calc
    _ ≤ (|t| *R^(2/3:ℝ)+1)*(2/R)+2/R :=
      add_le_add (mul_le_mul hBias hRate hQ (by positivity)) hF
    _ ≤ (2*(|t|+2))*(R^(2/3:ℝ)/R) := by
      have hh := div_le_div_of_nonneg_right (show 2*(|t| * R^(2/3:ℝ)+1)+2≤2*(|t|+2)*R^(2/3:ℝ) by linarith only [hOne]) hR0.le
      convert hh using 1 <;> ring
    _ ≤ R^(η/2)*(R^(2/3:ℝ)/R) := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = R^(-1/3+η/2) := by
      rw [show -1/3+η/2=(η/2+2/3)-1 by ring, Real.rpow_sub hR0,Real.rpow_one,Real.rpow_add hR0]
      ring

set_option maxHeartbeats 1900000 in
theorem native_critical_adjacency_at_deterministic_nominal_size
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
      ∀ ε : ℝ,0≤ε →
      nativeActualStopHoleTV G (initCanonical univ r hr) n (nativeLateStart T) T d q hq h1≤ε →
      EventTVBound (nativeHostHoleLabelledLaw G univ r hr d).mass
        (nativeERResidualOrdinalLaw r q hq h1).mass (ε+E n) := by
  obtain ⟨η,ξ,E,hEq,hη,hξ,hE,hNative⟩ := native_true_critical_whole_labelled_adjacency_conditional a ha ha'
  refine ⟨η,ξ,E,hEq,hη,hξ,hE,?_⟩
  filter_upwards [hNative,native_nominal_size_in_critical_corridor t η hη,
    native_nominal_density_critical_window_transfer η hη,
    native_tuned_horizon_eventually a (by linarith)] with n hNative hSize hTransfer hT
  intro z hG d
  dsimp only
  intro hD hEnergy
  let r := nativeNominalCriticalSize n t
  let T := nativeDensityTunedHorizon n a
  obtain ⟨hrL,hrU,hr,hNom⟩ := hSize
  have hr' : r≤(univ : Finset (Fin n)).card := by simpa only [Finset.card_univ,Fintype.card_fin] using hr
  have hR0 : (0:ℝ)<√(n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast d.isLt.pos)
  have hr0 : 0<r := by
    have hh : (0:ℝ)<r := hR0.trans_le hrL
    exact_mod_cast hh
  let dR : Fin r := ⟨0,hr0⟩
  have hWin := hTransfer r (FixedRawHostWindow.mean (terminalSampleHost n z))
    (nativeDegreeScale n) hrU hD hNom
  exact ⟨hr',hNative z hG r T hr' d dR hrL hrU hT.1 hT.2 hWin hEnergy⟩

#print axioms native_nominal_size_in_critical_corridor
#print axioms native_critical_adjacency_at_deterministic_nominal_size
end
end JSP960.CriticalQuery.FixedSample
