module

public import TerminalEdgeMassNativePrefixHitResidualClosure
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedTaylorLog
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_hit_denom_quadratic (y u ε : ℝ) (hy : y≤1/2) (hε : |y|≤ε) :
    (u/(1-y))^2≤4*u^2 ∧ (u/(1-y)-u)^2≤4*ε^2*u^2 := by
  have hp : 0<1-y := by linarith
  have h1 : |u/(1-y)|≤2*|u| := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    nlinarith only [mul_nonneg (abs_nonneg u) (show 0≤1-2*y by linarith)]
  have h2 : |u/(1-y)-u|≤2*ε*|u| := by
    have hEq : u/(1-y)-u=y*(u/(1-y)) := by field_simp; ring
    rw [hEq,abs_mul]
    exact (mul_le_mul hε h1 (abs_nonneg _) ((abs_nonneg y).trans hε)).trans_eq (by ring)
  constructor
  · have H := pow_le_pow_left₀ (abs_nonneg (u/(1-y))) h1 2
    rw [sq_abs,mul_pow,sq_abs] at H
    nlinarith only [H]
  · have H := pow_le_pow_left₀ (abs_nonneg (u/(1-y)-u)) h2 2
    rw [sq_abs,mul_pow,mul_pow,sq_abs] at H
    nlinarith only [H]

theorem degree_gate_finite_hit_denom_norm {ι : Type*} (S : Finset ι)
    (u y : ι→ℝ) (ε K : ℝ)
    (hy : ∀ i∈S,y i≤1/2 ∧ |y i|≤ε)
    (hbudget : (∑ i∈S,(u i)^2)≤K) :
    (∑ i∈S,(u i/(1-y i))^2)≤4*K ∧
      (∑ i∈S,(u i/(1-y i)-u i)^2)≤4*ε^2*K := by
  constructor
  · refine (sum_le_sum (fun i hi=>(degree_gate_hit_denom_quadratic (y i) (u i) ε (hy i hi).1 (hy i hi).2).1)).trans ?_
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left hbudget (by norm_num)
  · refine (sum_le_sum (fun i hi=>(degree_gate_hit_denom_quadratic (y i) (u i) ε (hy i hi).1 (hy i hi).2).2)).trans ?_
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left hbudget (by positivity)

#print axioms degree_gate_finite_hit_denom_norm
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
