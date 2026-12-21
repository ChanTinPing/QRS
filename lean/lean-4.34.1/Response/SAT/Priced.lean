module

public import Response.SAT.Plus
public import Response.SAT.Minus
public import Response.SAT.Form
@[expose] public section
open Real
noncomputable section
namespace Response.SAT.Reflection

theorem plus_value (x : ℝ) :
    plus.eval x = 10^12 * cleared 0.066910 0.570841 0.118672 0.75 0.115608 x := by
  norm_num [plus,Jet.eval,Coeff.eval,cleared]
  rw [show x*2=x+x by ring,exp_add]
  ring

theorem minus_value (x : ℝ) :
    minus.eval x = 10^12 * exp x ^ 2 *
      cleared 0.066910 0.570841 0.118672 0.75 0.115608 (-x) := by
  norm_num [minus,Jet.eval,Coeff.eval,cleared]
  rw [show x*2=x+x by ring,exp_add,exp_neg]
  have hx := (exp_pos x).ne'
  field_simp
  ring

theorem two_pole_price : Price 0.066910 0.570841 0.118672 0.75 0.115608 := by
  apply Price.of_cleared (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro x
  rcases le_total 0 x with h|h
  · have hh := Plus.lower h
    rw [plus_value] at hh
    exact nonneg_of_mul_nonneg_right hh (by norm_num)
  have hh := Minus.lower (neg_nonneg.mpr h)
  rw [minus_value,neg_neg] at hh
  exact nonneg_of_mul_nonneg_right hh (by positivity)
end Response.SAT.Reflection
#print axioms Response.SAT.Reflection.two_pole_price
