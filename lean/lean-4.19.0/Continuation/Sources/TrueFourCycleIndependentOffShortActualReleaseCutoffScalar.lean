module

public import TrueFourCycleIndependentOffShortActualReleaseEndpointBudget
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology
noncomputable section

/-- Deterministic depth of the charged marked path, separate from the
(common, potentially much larger) scanner fuel. -/
def offShortReleaseCutoff (L N : ℕ) : ℕ := 2*L+⌈(Real.log (N:ℝ))^2⌉₊

theorem off_short_release_cutoff_scalar (L : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      ((offShortReleaseCutoff L N+1:ℕ):ℝ)≤(N:ℝ)^offShortReleaseV ∧
      ∀ h : ℝ,1≤h→h≤N→
        (2:ℝ)⁻¹^(offShortReleaseCutoff L N-2*L)*(9*Real.exp 4)*h^2≤9*Real.exp 4 ∧
        (9*Real.exp 4)*(2:ℝ)⁻¹^(offShortReleaseCutoff L N+1)*h^2≤9*Real.exp 4 := by
  have hv : 0<offShortReleaseV := off_short_release_exponents.1
  let v := offShortReleaseV
  have hNcast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hTiny := hNcast.eventually ((isLittleO_log_rpow_atTop (show 0<v/2 by linarith)).bound
    (show (0:ℝ)<1/2 by norm_num))
  have hLarge := ((tendsto_rpow_atTop hv).comp hNcast).eventually_ge_atTop (4*(L:ℝ)+4)
  filter_upwards [hTiny,hLarge,(Real.tendsto_log_atTop.comp hNcast).eventually_ge_atTop 8,
    eventually_ge_atTop (12:ℕ)] with N ht hL hLog hn
  change 4*(L:ℝ)+4 ≤ (N:ℝ)^offShortReleaseV at hL
  change 8 ≤ Real.log (N:ℝ) at hLog
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hR : 0≤(N:ℝ)^(v/2) := by positivity
  have hlog : Real.log (N:ℝ)≤(1/2)*(N:ℝ)^(v/2) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hN1),abs_of_nonneg hR] using ht
  have hLg : (Real.log (N:ℝ))^2≤(N:ℝ)^v/4 := by
    have hp := pow_le_pow_left₀ (Real.log_nonneg hN1) hlog 2
    have hP : ((N:ℝ)^(v/2))^2=(N:ℝ)^v := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hN0.le]
      congr 1
      push_cast
      ring
    nlinarith only [hp,hP]
  constructor
  · have hceil := Nat.ceil_lt_add_one (sq_nonneg (Real.log (N:ℝ)))
    unfold offShortReleaseCutoff
    push_cast
    dsimp only [v] at hLg
    exact le_of_lt (by linarith only [hceil,hLg,hL,Nat.cast_nonneg (α:=ℝ) L])
  · intro h hh hhN
    have h2 : 1/2≤Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (show 0<(2:ℝ)⁻¹ by norm_num)
      rw [Real.log_inv] at h
      norm_num at h
      linarith
    let K := ⌈(Real.log (N:ℝ))^2⌉₊
    have hK : 4*Real.log (N:ℝ)≤(K:ℝ)*Real.log 2 := by
      have hc := Nat.le_ceil ((Real.log (N:ℝ))^2)
      have hMul := mul_le_mul_of_nonneg_right hc (show 0≤Real.log 2 by linarith)
      have hLog2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (Real.log (N:ℝ)))
      nlinarith only [hMul,hLog2,mul_nonneg (Real.log_nonneg hN1) (sub_nonneg.mpr hLog)]
    have hPow : (N:ℝ)^4≤(2:ℝ)^K := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow,Real.log_pow]
      exact hK
    have hH : h^2≤(2:ℝ)^K := (pow_le_pow_left₀ (by linarith) hhN 2).trans
      ((pow_le_pow_right₀ hN1 (show 2≤4 by decide)).trans hPow)
    have hInv : (2:ℝ)⁻¹^K*h^2≤1 := by
      rw [inv_pow,inv_mul_eq_div]
      exact (div_le_iff₀ (by positivity)).mpr (by simpa using hH)
    have hCut : offShortReleaseCutoff L N-2*L=K := by unfold offShortReleaseCutoff K; omega
    have hTail : (2:ℝ)⁻¹^(offShortReleaseCutoff L N+1)≤(2:ℝ)⁻¹^K := by
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (by unfold offShortReleaseCutoff K; omega)
    constructor
    · rw [hCut]
      calc
        _ = (9*Real.exp 4)*((2:ℝ)⁻¹^K*h^2) := by ring
        _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hInv (by positivity)
    · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTail (by positivity)) (sq_nonneg h) |>.trans ?_
      calc
        _ = (9*Real.exp 4)*((2:ℝ)⁻¹^K*h^2) := by ring
        _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hInv (by positivity)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
