module

public import CriticalQueryActualLateNativeSignedInputs
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Filter JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

/-- A fixed walk length for the genuine shrinking terminal host gap.
The bound holds for each physical window, not just on the abstract
uniform-label model. -/
theorem native_fifo_fixed_walk_mixing (b : ℝ) :
    ∃ m : ℕ, ∀ᶠ n : ℕ in atTop, ∀ z : OriginalRank n,
      terminalHostDegreeBad n z=false →
      ∀ W : FixedRawHostWindow (terminalSampleHost n z),
      W.spectral=nativeFIFOSpectralScale n →
      (FixedRawHostWindow.ω (terminalSampleHost n z) W)^m*(2*(n:ℝ))≤(n:ℝ)^(-b) := by
  let ε := nativeFIFOMixExponent
  have he : 0<ε := nativeFIFOMixExponent_pos
  obtain ⟨m,hm⟩ := exists_nat_gt ((b+1)/ε)
  have hm' : b+1<ε*(m:ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp hm
  have hExp : -ε*(m:ℝ)+1 < -b := by linarith
  refine ⟨m,?_⟩
  filter_upwards [native_fifo_window_mix_decay,eventually_gt_atTop (0:ℕ),
    eventual_const_rpow_absorption (c:=2) hExp] with n hMix hn hConst
  intro z hz W hw
  have h0 : (0:ℝ)<n := by exact_mod_cast hn
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hMix z hz W hw) m)
    (show 0≤2*(n:ℝ) by positivity)
  rw [←Real.rpow_mul_natCast h0.le] at h
  refine h.trans ?_
  have hh : ((n:ℝ)^(-ε*(m:ℝ)))*(2*(n:ℝ))=2*(n:ℝ)^(-ε*(m:ℝ)+1) := by
    rw [Real.rpow_add h0,Real.rpow_one]
    ring
  change ((n:ℝ)^(-ε*(m:ℝ)))*(2*(n:ℝ))≤(n:ℝ)^(-b)
  rw [hh]
  exact hConst

/-- Finite critical-window correction for the root budget. -/
theorem native_fifo_critical_root_budget (R D δ : ℝ) (hR : 2≤R) (hD : R/2≤D)
    (hδ : 0≤δ) :
    let p := D/(R^2-1)
    let M := ⌈δ/p⌉₊
    δ≤(M:ℝ)*p ∧ (M:ℝ)≤1+2*R*δ := by
  dsimp only
  let p := D/(R^2-1)
  let M := ⌈δ/p⌉₊
  have hR0 : 0<R := by linarith
  have hN : 0<R^2-1 := by nlinarith only [hR,sq_nonneg (R-2)]
  have hD0 : 0<D := (half_pos hR0).trans_le hD
  have hp0 : 0<p := div_pos hD0 hN
  have hp : (1:ℝ)/(2*R)≤p := by
    change _≤D/(R^2-1)
    apply (le_div_iff₀ hN).mpr
    refine le_trans ?_ hD
    rw [one_div_mul_eq_div]
    apply (div_le_iff₀ (show 0<2*R by positivity)).mpr
    nlinarith
  have hCeil := Nat.ceil_lt_add_one (div_nonneg hδ hp0.le)
  change (M:ℝ)<δ/p+1 at hCeil
  refine ⟨(div_le_iff₀ hp0).mp (Nat.le_ceil (δ/p)), ?_⟩
  have h := div_le_div_of_nonneg_left hδ (by positivity : 0<(1:ℝ)/(2*R)) hp
  have hEq : δ/(1/(2*R))=2*R*δ := by rw [one_div,div_inv_eq_mul]; ring
  rw [hEq] at h
  change (M:ℝ)≤1+2*R*δ
  linarith only [h,hCeil]

#print axioms native_fifo_fixed_walk_mixing
#print axioms native_fifo_critical_root_budget
end
end JSP960.CriticalQuery.FixedSample
