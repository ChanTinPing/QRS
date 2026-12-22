module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
@[expose] public section

/-! Exponentially weighted absorption for the two coupled positive
Volterra inequalities in the genuine one-root four-cycle transfer. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set
noncomputable section

theorem weighted_linear_kernel_integral (u : ℝ) :
    (∫ v in (0:ℝ)..u, (u-v) * Real.exp (v-u)) =
      1 - (u+1)*Real.exp (-u) := by
  let F (x : ℝ) := (u+1-x) * Real.exp (x-u)
  have hDeriv (x : ℝ) : HasDerivAt F ((u-x)*Real.exp (x-u)) x := by
    unfold F
    have hA : HasDerivAt (fun y : ℝ => u + 1 - y) (-1) x := by
      have hfun : ((fun _ : ℝ => u + 1) - id) = (fun y : ℝ => u + 1 - y) := by
        funext y
        rfl
      simpa only [hfun, zero_sub] using (hasDerivAt_const x (u + 1)).sub (hasDerivAt_id x)
    have hB : HasDerivAt (fun y : ℝ => Real.exp (y - u)) (Real.exp (x - u)) x := by
      simpa using ((hasDerivAt_id x).sub_const u).exp
    convert hA.mul hB using 1
    ring
  have hC : Continuous (fun x => (u-x)*Real.exp (x-u)) :=
    (continuous_const.sub continuous_id).mul (Real.continuous_exp.comp (continuous_id.sub continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hDeriv x)
    (hC.intervalIntegrable 0 u)]
  unfold F
  simp [show u+1-u = 1 by ring]

theorem exp_weighted_linear_kernel_le_one {u : ℝ} (hu : 0 ≤ u) :
    (∫ v in (0:ℝ)..u, (u-v) * Real.exp (v-u)) ≤ 1 := by
  rw [weighted_linear_kernel_integral]
  have h : 0 ≤ (u+1)*Real.exp (-u) :=
    mul_nonneg (by linarith) (Real.exp_pos _).le
  linarith

/-- Positive scalar form of the endpoint argument. The driver A may
already include a nonnegative integrated marked error (held fixed for
the entire interval). No approximation of the signed transfer itself
is part of this deterministic lemma. -/
theorem weighted_volterra_absorption {S P b A : ℝ} {X Y : ℝ → ℝ}
    (hS : 0 ≤ S) (hP : 0 ≤ P) (hb : 0 ≤ b) (hSmall : P^2*b < 1)
    (hX : Continuous X) (hXpos : ∀ u ∈ Icc 0 S, 0 ≤ X u)
    (hMain : ∀ u ∈ Icc 0 S, X u ≤ P * (A * Real.exp u + Y u))
    (hAux : ∀ u ∈ Icc 0 S,
      Y u ≤ P * (A * Real.exp u + b * ∫ v in (0:ℝ)..u, (u-v) * X v)) :
    ∀ u ∈ Icc 0 S, X u ≤ ((P + P^2) * A / (1-P^2*b)) * Real.exp u := by
  let W (u : ℝ) := X u / Real.exp u
  have hW : Continuous W := hX.div Real.continuous_exp (fun u => (Real.exp_pos u).ne')
  obtain ⟨m, hm, hMax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) S).Nonempty from ⟨0, le_rfl, hS⟩) hW.continuousOn
  let M := W m
  have hM0 : 0 ≤ M := div_nonneg (hXpos m hm) (Real.exp_pos _).le
  have hM (u : ℝ) (hu : u ∈ Icc 0 S) : X u ≤ M * Real.exp u :=
    (div_le_iff₀ (Real.exp_pos _)).mp (hMax hu)
  have hInt (u : ℝ) (hu : u ∈ Icc 0 S) :
      (∫ v in (0:ℝ)..u, (u-v)*X v) ≤ M * Real.exp u := by
    have h₁ : Continuous (fun v => (u-v)*X v) := (continuous_const.sub continuous_id).mul hX
    have h₂ : Continuous (fun v => (u-v)*(M * Real.exp v)) :=
      (continuous_const.sub continuous_id).mul (continuous_const.mul Real.continuous_exp)
    have hi := intervalIntegral.integral_mono_on (μ:=volume) hu.1
      (h₁.intervalIntegrable 0 u) (h₂.intervalIntegrable 0 u) (fun v hv =>
        mul_le_mul_of_nonneg_left (hM v ⟨hv.1,hv.2.trans hu.2⟩) (sub_nonneg.mpr hv.2))
    calc
      (∫ v in (0:ℝ)..u, (u-v)*X v) ≤ ∫ v in (0:ℝ)..u, (u-v)*(M*Real.exp v) := hi
      _ = (M*Real.exp u) * ∫ v in (0:ℝ)..u, (u-v)*Real.exp (v-u) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro v _
        dsimp only
        rw [Real.exp_sub]
        have hp : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
        field_simp [hp]
      _ ≤ M*Real.exp u := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (exp_weighted_linear_kernel_le_one hu.1) (mul_nonneg hM0 (Real.exp_pos _).le)
  have hAll (u : ℝ) (hu : u ∈ Icc 0 S) :
      X u ≤ ((P+P^2)*A+P^2*b*M)*Real.exp u := by
    have H := (hMain u hu).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (hAux u hu) _) hP)
    have H' := mul_le_mul_of_nonneg_left (hInt u hu) (mul_nonneg (sq_nonneg P) hb)
    nlinarith
  have hAt : M ≤ (P+P^2)*A+P^2*b*M :=
    (div_le_iff₀ (Real.exp_pos m)).mpr (hAll m hm)
  have hBound : M ≤ (P+P^2)*A/(1-P^2*b) := by
    apply (le_div_iff₀ (sub_pos.mpr hSmall)).2
    nlinarith
  intro u hu
  exact (hM u hu).trans (mul_le_mul_of_nonneg_right hBound (Real.exp_pos _).le)

end
end JSP960.TrueFourCycle
