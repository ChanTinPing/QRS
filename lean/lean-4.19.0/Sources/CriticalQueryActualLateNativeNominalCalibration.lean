module

public import CriticalQueryActualLateNativeDensityTuning
@[expose] public section

/-! Deterministic nominal centering does not follow from host-adaptive
tuning; this is the exact extra density-sensitivity bridge. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

set_option maxHeartbeats 1300000 in
theorem native_nominal_density_critical_window_transfer (η : ℝ) (hη : 0<η) :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ D D₀ : ℝ,
      let R := √(n:ℝ)
      (r:ℝ)≤2*R → |D-D₀|≤R^(2/3+η/2) →
      |(r:ℝ)*(D₀/((n:ℝ)-1))-1|≤R^(-1/3+η/2) →
      |(r:ℝ)*(D/((n:ℝ)-1))-1|≤R^(-1/3+η) := by
  have hA := eventual_const_rpow_absorption (c:=5) (show (-1/3+η/2)/2<(-1/3+η)/2 by linarith)
  filter_upwards [eventually_ge_atTop (4:ℕ),hA] with n hn hA
  intro r D D₀
  dsimp only
  intro hr hD hCrit
  let R := √(n:ℝ)
  let N := (n:ℝ)
  have hn4 : (4:ℝ)≤N := by change (4:ℝ)≤(n:ℝ); exact_mod_cast hn
  have hN0 : 0<N := by linarith
  have hN1 : 0<N-1 := by linarith
  have hR0 : 0<R := Real.sqrt_pos.mpr hN0
  have hR2 : R^2=N := Real.sq_sqrt hN0.le
  have hp : 0≤(r:ℝ)/(N-1) := by positivity
  have hp' : (r:ℝ)/(N-1)≤4/R := by
    have h := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) r) (half_pos hN0) (show N/2≤N-1 by linarith)
    have h' := div_le_div_of_nonneg_right hr (half_pos hN0).le
    apply h.trans (h'.trans_eq ?_)
    rw [←hR2]
    field_simp [hR0.ne']
    ring
  have hBias : ((r:ℝ)/(N-1))*|D-D₀|≤4*R^(-1/3+η/2) := by
    have h := mul_le_mul hp' hD (abs_nonneg _) (show 0≤4/R by positivity)
    apply h.trans_eq
    rw [show -1/3+η/2=(2/3+η/2)-1 by ring,Real.rpow_sub hR0,Real.rpow_one]
    ring
  have hT : 5*R^(-1/3+η/2)≤R^(-1/3+η) := by
    rw [native_sqrt_power_to_population,native_sqrt_power_to_population]
    exact hA
  change |(r:ℝ)*(D/(N-1))-1|≤_
  rw [show (r:ℝ)*(D/(N-1))-1=((r:ℝ)*(D₀/(N-1))-1)+(r:ℝ)/(N-1)*(D-D₀) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hp]
  exact (add_le_add hCrit hBias).trans ((le_of_eq (by ring)).trans hT)

#print axioms native_nominal_density_critical_window_transfer
end
end JSP960.CriticalQuery.FixedSample
