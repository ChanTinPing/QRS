module

public import Palomar.Regular.Statement
public import DotRegularActualFinal
import Mathlib.Tactic.Linarith

@[expose] public section

open Filter Real
open scoped Topology

namespace Response.Regular.DotOuter

/-- The locator lies in the certified uniqueness window. The strict sign
comes from the boundary certificate, while uniqueness compares against
every root of the equation with positive vertex factor. -/
theorem regular_boundary_root :
    ∀ᶠ k : ℕ in atTop, ∃ p : ℝ,
      warningRoot k (locator k) p ∧ ∀ x : ℝ,
        x ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
        0 < Z x k (locator k - 1) →
        (1-k*x) = Y x k (locator k - 1) / Z x k (locator k - 1) → x = p := by
  have logGrows : Tendsto (fun k : ℕ => log (k : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [boundary_certificate, window_unique 7, eventually_ge_atTop 6,
    logGrows.eventually (eventually_ge_atTop 1)] with k bounds unique hk logBound
  have h₁ := locator_step (k := k - 3) (by omega)
  have h₂ := locator_step (k := k - 2) (by omega)
  have h₃ := locator_step (k := k - 1) (by omega)
  have hd : 3 ≤ locator k := by
    rw [show k - 3 + 1 = k - 2 by omega] at h₁
    rw [show k - 2 + 1 = k - 1 by omega] at h₂
    rw [show k - 1 + 1 = k by omega] at h₃
    omega
  obtain ⟨lower, upper, ⟨p, root, _⟩, _⟩ := (bounds (locator k) hd).2.2 rfl
  have window : |((locator k - 1 : ℕ) : ℝ) - 2*k*log k| ≤ 7*log k := by
    rw [Nat.cast_sub (by omega : 1 ≤ locator k), Nat.cast_one]
    unfold deficit at lower upper
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨q, _, same⟩ := unique _ window
  have pEq := same p ⟨root.1, root.2.1, (eq_div_iff root.2.1.ne').mp root.2.2.1⟩
  refine ⟨p, root, fun x interval pos eq => ?_⟩
  exact (same x ⟨interval, pos, (eq_div_iff pos.ne').mp eq⟩).trans pEq.symm

end Response.Regular.DotOuter

namespace Palomar.Regular

private theorem locator_eq (k : ℕ) : locator k = Response.Regular.locator k := by
  with_unfolding_all rfl

private theorem chosen_eq (d : ℕ) : chosen d = Response.Regular.chosen d := by
  unfold chosen
  simp only [locator_eq]
  let palettes := {k : ℕ | 3 ≤ k ∧ d ≤ Response.Regular.locator k}
  have original_mem : Response.Regular.chosen d ∈ palettes := Response.Regular.chosen_spec d
  have least_mem : sInf palettes ∈ palettes := Nat.sInf_mem ⟨_, original_mem⟩
  change sInf palettes = Response.Regular.chosen d
  apply le_antisymm (Nat.sInf_le original_mem)
  by_contra! earlier
  exact (Response.Regular.below least_mem.1 earlier).not_ge least_mem.2

private theorem endpoint_eq (k : ℕ) (c : ℝ) : endpoint k c = Response.Regular.endpoint k c := by
  with_unfolding_all rfl

private theorem hit_eq (p : ℝ) (r j : ℕ) : hit p r j = Response.Regular.hit p r j := by
  induction j generalizing r with
  | zero => cases r <;> rfl
  | succ j ih =>
    cases r with
    | zero => rfl
    | succ r => rw [hit, Response.Regular.hit, ih, ih]

private theorem Z_eq (p : ℝ) (k j : ℕ) : Z p k j = Response.Regular.Z p k j := by
  simp only [Z, Response.Regular.Z, hit_eq]

private theorem Y_eq (p : ℝ) (k j : ℕ) : Y p k j = Response.Regular.Y p k j := by
  simp only [Y, Response.Regular.Y, Z_eq, hit_eq]

private theorem warningRoot_eq (k d : ℕ) (p : ℝ) :
    warningRoot k d p = Response.Regular.warningRoot k d p := by
  simp only [warningRoot, Response.Regular.warningRoot, endpoint_eq, Z_eq, Y_eq]
  with_unfolding_all rfl

private theorem positiveAt_eq (k : ℕ) : positiveAt k = Response.Regular.positiveAt k := by
  simp only [positiveAt, Response.Regular.positiveAt, locator_eq, warningRoot_eq, Z_eq]
  with_unfolding_all rfl

private theorem exactAnswer_eq (d : ℕ) : exactAnswer d = Response.Regular.DotOuter.exactAnswer d := by
  have condition :
      (d = locator (chosen d) ∧ ¬positiveAt (chosen d)) ↔
        (d = Response.Regular.locator (Response.Regular.chosen d) ∧
          ¬Response.Regular.positiveAt (Response.Regular.chosen d)) := by
    simp only [locator_eq, positiveAt_eq, chosen_eq]
  unfold exactAnswer Response.Regular.DotOuter.exactAnswer
  by_cases h : d = locator (chosen d) ∧ ¬positiveAt (chosen d)
  · rw [ite_eq_left h, ite_eq_left (condition.mp h), chosen_eq]
  · rw [ite_eq_right h, ite_eq_right (mt condition.mpr h), chosen_eq]

private theorem cdf_eq (d k n : ℕ) : cdf d k n = Response.Regular.cdf d k n := by
  with_unfolding_all rfl

private theorem mass_eq (d k n : ℕ) : mass d k n = Response.Regular.mass d k n := by
  with_unfolding_all rfl

private theorem admissible_eq (d : ℕ) : admissible d = Response.Regular.admissible d := by
  with_unfolding_all rfl

theorem regular_boundary_root :
    ∀ᶠ k : ℕ in atTop, ∃ p : ℝ,
      warningRoot k (locator k) p ∧ ∀ x : ℝ,
        x ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
        0 < Z x k (locator k - 1) →
        (1-k*x) = Y x k (locator k - 1) / Z x k (locator k - 1) → x = p := by
  simpa only [warningRoot_eq, locator_eq, endpoint_eq, Z_eq, Y_eq] using
    Response.Regular.DotOuter.regular_boundary_root

theorem regular_sides_actual :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, 3 ≤ d →
      (d < locator k ∨ d = locator k ∧ positiveAt k →
        Tendsto (cdf d k) (admissible d) (𝓝 1)) ∧
      (locator k < d ∨ d = locator k ∧ ¬positiveAt k →
        Tendsto (cdf d k) (admissible d) (𝓝 0)) := by
  have cdf_eq' (d k : ℕ) : cdf d k = Response.Regular.cdf d k := funext (cdf_eq d k)
  simpa only [locator_eq, positiveAt_eq, cdf_eq', admissible_eq] using
    Response.Regular.DotOuter.regular_sides_actual

theorem regular_chromatic_actual :
    ∀ᶠ d : ℕ in atTop, Tendsto (mass d (exactAnswer d)) (admissible d) (𝓝 1) := by
  have mass_eq' (d k : ℕ) : mass d k = Response.Regular.mass d k := funext (mass_eq d k)
  simpa only [mass_eq', exactAnswer_eq, admissible_eq] using
    Response.Regular.DotOuter.regular_chromatic_actual

end Palomar.Regular
