module

public import CriticalQueryTrueResidualForestActualFrozenUniform
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset Poissonization Reference
noncomputable section
variable {A : Type*} [Fintype A]

/-- Weighted conditional square-root budgets are paid after averaging.
The weights need only form a subprobability, e.g. good first-stop tapes. -/
theorem forest_average_sqrt_subprobability
    (μ D : A→ℝ) (hμ : ∀ a,0≤μ a) (hD : ∀ a,0≤D a)
    (hMass : ∑ a,μ a≤1) :
    (∑ a,μ a*Real.sqrt (D a))≤Real.sqrt (∑ a,μ a*D a) := by
  let x := fun a=>Real.sqrt (μ a)
  let y := fun a=>Real.sqrt (μ a*D a)
  have hx (a) : (x a)^2=μ a := Real.sq_sqrt (hμ a)
  have hy (a) : (y a)^2=μ a*D a := Real.sq_sqrt (mul_nonneg (hμ a) (hD a))
  have hxy (a) : x a*y a=μ a*Real.sqrt (D a) := by
    unfold x y
    rw [Real.sqrt_mul (hμ a),←mul_assoc,←pow_two,Real.sq_sqrt (hμ a)]
  have h2 := sum_mul_sq_le_sq_mul_sq univ x y
  simp only [hx,hy,hxy] at h2
  have h0 : 0≤∑ a,μ a*D a := sum_nonneg (fun a _=>mul_nonneg (hμ a) (hD a))
  have h1 := h2.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hMass h0)
  have h3 : 0≤∑ a,μ a*Real.sqrt (D a) := sum_nonneg (fun a _=>mul_nonneg (hμ a) (Real.sqrt_nonneg _))
  exact (Real.le_sqrt h3 h0).mpr h1

#print axioms forest_average_sqrt_subprobability
end
end JSP960.CriticalQuery.Predictable
