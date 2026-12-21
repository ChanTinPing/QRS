module

public import ERPublicPrice
@[expose] public section

/-! Uniform row bound. The growing clipping constant occurs only
inside a logarithm. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open scoped Classical Topology

def billSlack (h : ℕ) (C p x : ℝ) :=
  2 * (SATGraph.price (x^(40*h)) x⁻¹ * (C*((2*h+2*(h:ℝ)^2+h)*x⁻¹)) + x⁻¹) +
    2 * SATGraph.recost h x⁻¹ C ((2/p)*x⁻¹)

theorem row_upper {H h T : ℕ} {D C p ρ x : ℝ} (pos : 0 < x)
    (hp : 0 < p) (hc : 0 ≤ C) (hρ : 0 ≤ ρ) (hr : ρ ≤ 2*x⁻¹)
    (large : x ≤ H) (balance : D ≤ (T:ℝ)*(x⁻¹)^4) :
    SingleWindowData.rowError H h T x⁻¹ D (x^(40*h)) x⁻¹ C ρ (ρ/(ρ+p)) ≤
      (4*(x⁻¹)^3*T)*billSlack h C p x := by
  have pK : 0 ≤ SATGraph.price (x^(40*h)) x⁻¹ := by unfold SATGraph.price; positivity
  have pC : 0 ≤ SATGraph.price C x⁻¹ := by unfold SATGraph.price; positivity
  refine le_trans (b:=SingleWindowData.rowError H h T x⁻¹ (T*(x⁻¹)^4)
    (x^(40*h)) x⁻¹ C ρ (ρ/(ρ+p))) ?_ ?_
  · unfold SingleWindowData.rowError SATGraph.tariff
    gcongr
  rw [center_error_scale _ _ _ rfl,billSlack]
  have theta : ρ/(ρ+p) ≤ (2/p)*x⁻¹ := by
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_left hρ hp (le_add_of_nonneg_left hρ)).trans
      (div_le_div_of_nonneg_right hr hp.le)
  have fine : h*ρ + 2*((h:ℝ)^2/H) + h*x⁻¹ ≤ (2*h+2*(h:ℝ)^2+h)*x⁻¹ := by
    rw [div_eq_mul_inv]
    have hm := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) h)
    have hi := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le pos large)
      (sq_nonneg (h:ℝ))
    rw [one_div,one_div] at hi
    linarith only [hm,hi]
  unfold SATGraph.recost
  gcongr

end Response.ERLower.Macro
