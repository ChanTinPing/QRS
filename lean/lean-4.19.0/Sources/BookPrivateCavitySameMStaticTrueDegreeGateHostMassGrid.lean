module

public import BookPrivateCavitySameMStaticTrueDegreeGateMovingBudget
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Real
open scoped BigOperators
noncomputable section

theorem degree_gate_mass_grid_inverse_two_step (x : ℝ) (hx : 3<x) :
    1/x^2≤((1/(x-3))-(1/x))/3 := by
  have h : 0<x:=by linarith
  have hd : 0<x-3 := by linarith
  rw [show ((1/(x-3))-(1/x))/3=1/(x*(x-3)) by field_simp [h.ne',hd.ne']; ring]
  apply div_le_div_of_nonneg_left (by norm_num) (mul_pos h hd)
  nlinarith only [h]

theorem degree_gate_mass_grid_inverse_three_step (x : ℝ) (hx : 3<x) :
    1/x^3≤((1/(x-3)^2)-(1/x^2))/6 := by
  have h : 0<x := by linarith
  have hd : 0<x-3 := by linarith
  rw [show ((1/(x-3)^2)-(1/x^2))/6=(2*x-3)/(2*(x-3)^2*x^2) by
    field_simp [h.ne',hd.ne']
    ring]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  show (1:ℝ)*(2*(x-3)^2*x^2)≤(2*x-3)*x^3
  have he : (2*x-3)*x^3-(1:ℝ)*(2*(x-3)^2*x^2)=9*x^2*(x-2) := by ring
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg (by positivity) (by linarith)

theorem degree_gate_mass_grid_inverse_two (m : ℝ) (n : ℕ) (hm : 0<m-3*(n:ℝ)) :
    (∑ i∈range n,1/(m-3*(i:ℝ))^2)≤((1/(m-3*(n:ℝ)))-(1/m))/3 := by
  induction n with
  | zero=>simp
  | succ n ih =>
    push_cast at hm ⊢
    have h : 3<m-3*(n:ℝ) := by linarith
    rw [sum_range_succ]
    have H := add_le_add (ih (by linarith)) (degree_gate_mass_grid_inverse_two_step _ h)
    convert H using 1
    rw [show m-3*((n:ℝ)+1)=m-3*(n:ℝ)-3 by ring]
    ring

theorem degree_gate_mass_grid_inverse_three (m : ℝ) (n : ℕ) (hm : 0<m-3*(n:ℝ)) :
    (∑ i∈range n,1/(m-3*(i:ℝ))^3)≤((1/(m-3*(n:ℝ))^2)-(1/m^2))/6 := by
  induction n with
  | zero=>simp
  | succ n ih =>
    push_cast at hm ⊢
    have h : 3<m-3*(n:ℝ) := by linarith
    rw [sum_range_succ]
    have H := add_le_add (ih (by linarith)) (degree_gate_mass_grid_inverse_three_step _ h)
    convert H using 1
    rw [show m-3*((n:ℝ)+1)=m-3*(n:ℝ)-3 by ring]
    ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
