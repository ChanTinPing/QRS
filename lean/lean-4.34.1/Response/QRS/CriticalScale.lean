module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
@[expose] public section

/-! The scalar reciprocal clock for positive critical loss. -/

namespace Response.QRS.Nested
open Filter Finset Topology

theorem inverse_step_of_quadratic {x : ℕ → ℝ} (hx : ∀ n, 0 < x n)
    (h0 : Tendsto x atTop (𝓝 0)) {B : ℝ}
    (hB : Tendsto (fun n => (x n - x (n+1))/(x n)^2) atTop (𝓝 B)) :
    Tendsto (fun n => (x (n+1))⁻¹ - (x n)⁻¹) atTop (𝓝 B) := by
  let d (n : ℕ) := (x n - x (n+1))/(x n)^2
  have de : Tendsto d atTop (𝓝 B) := hB
  have hrat : Tendsto (fun n => x (n+1)/x n) atTop (𝓝 1) := by
    have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := hc.sub (de.mul h0)
    simp only [mul_zero,sub_zero] at h
    refine h.congr (fun n => ?_)
    dsimp only [d]
    field_simp [(hx n).ne']
    ring
  have h := de.div hrat (show (1 : ℝ) ≠ 0 by norm_num)
  simp only [div_one] at h
  refine h.congr fun n => ?_
  change d n / (x (n+1)/x n) = _
  dsimp only [d]
  field_simp [(hx n).ne', (hx (n+1)).ne']

/-- A positive loss tending to zero, with relative quadratic decrement
tending to a positive B, has asymptotic scale 1/(Bn). -/
theorem critical_scale {x : ℕ → ℝ} (hx : ∀ n, 0 < x n)
    (h0 : Tendsto x atTop (𝓝 0)) {B : ℝ} (hBp : 0 < B)
    (hB : Tendsto (fun n => (x n - x (n+1))/(x n)^2) atTop (𝓝 B)) :
    Tendsto (fun n : ℕ => (n : ℝ) * x n) atTop (𝓝 B⁻¹) := by
  have hi := inverse_step_of_quadratic hx h0 hB
  have hs := hi.cesaro
  have hsum (n : ℕ) : (∑ j ∈ range n, ((x (j+1))⁻¹ - (x j)⁻¹)) = (x n)⁻¹ - (x 0)⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih]
      ring
  simp only [hsum,mul_sub] at hs
  have hn : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (x 0)⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [zero_mul] using h.mul_const (x 0)⁻¹
  have hv := hs.add hn
  simp only [add_zero, sub_add_cancel] at hv
  have ht := hv.inv₀ hBp.ne'
  simpa only [mul_inv, inv_inv] using ht

end Response.QRS.Nested
