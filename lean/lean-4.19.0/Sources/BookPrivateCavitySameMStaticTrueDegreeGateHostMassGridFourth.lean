module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostMassGrid
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators

theorem degree_gate_mass_grid_inverse_four_step (x : ℝ) (hx : 3<x) :
    1/x^4≤((1/(x-3)^3)-(1/x^3))/9 := by
  obtain ⟨y,hy, rfl⟩ : ∃ y : ℝ, 0<y ∧ x=y+3 :=
    ⟨x-3, sub_pos.mpr hx, by ring⟩
  have hz : 0 < y+3 := by linarith
  have h1 : y+3-3=y := by ring
  rw [h1]
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<9)).2
  rw [le_sub_iff_add_le]
  rw [show 1/(y+3)^4*9 + 1/(y+3)^3 = (y+12)/(y+3)^4 by
    field_simp [hz.ne']; ring]
  apply (div_le_div_iff₀ (pow_pos hz _) (pow_pos hy _)).2
  have he : (y+3)^4 - (y+12)*y^3 = 54*y^2+108*y+81 := by ring
  apply sub_nonneg.mp
  rw [one_mul,he]
  positivity

theorem degree_gate_mass_grid_inverse_four (m : ℝ) (n : ℕ) (hm : 0<m-3*(n:ℝ)) :
    (∑ i∈range n,1/(m-3*(i:ℝ))^4)≤((1/(m-3*(n:ℝ))^3)-(1/m^3))/9 := by
  induction n with
  | zero=>simp
  | succ n ih =>
    push_cast at hm ⊢
    have h : 3<m-3*(n:ℝ) := by linarith
    rw [sum_range_succ]
    have H := add_le_add (ih (by linarith)) (degree_gate_mass_grid_inverse_four_step _ h)
    convert H using 1
    rw [show m-3*((n:ℝ)+1)=m-3*(n:ℝ)-3 by ring]
    ring

theorem degree_gate_mass_grid_square (m : ℝ) (n : ℕ) (hm : 0≤m-3*(n:ℝ)) :
    (∑ i∈range n,(m-3*(i:ℝ))^2)≤(m^3-(m-3*(n:ℝ))^3)/3 := by
  induction n with
  | zero=>simp
  | succ n ih =>
    push_cast at hm ⊢
    rw [sum_range_succ]
    have H := ih (by linarith)
    have he : (m-3*(n:ℝ))^3-(m-3*((n:ℝ)+1))^3 =
        3*((m-3*(n:ℝ))^2+(m-3*(n:ℝ))*(m-3*((n:ℝ)+1))+
          (m-3*((n:ℝ)+1))^2) := by ring
    have hx : 0 ≤ m-3*(n:ℝ) := by linarith
    have hprod := mul_nonneg hx hm
    have hsq := sq_nonneg (m-3*((n:ℝ)+1))
    linarith

end JSP960.BookPrivateCavity.SameM.DegreeEnergy

