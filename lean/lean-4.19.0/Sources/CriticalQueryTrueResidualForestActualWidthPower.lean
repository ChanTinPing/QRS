module

public import CriticalQueryTrueResidualForestActualSampledDegreePower
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Filter JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

theorem forest_width_all_polynomials (K : ℕ) (x : ℝ) (hx : 0<x) :
    ∃ a > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      (((⌈(n:ℝ)^a⌉₊:ℕ):ℝ)*2+5)^K≤(n:ℝ)^x := by
  let a := x/(2*((K:ℝ)+1))
  have ha : 0<a := by unfold a; positivity
  refine ⟨a,ha,?_⟩
  have hLt : a*(K:ℝ)<x := by
    unfold a
    have he : x/(2*((K:ℝ)+1))*(K:ℝ)=x*(K:ℝ)/(2*((K:ℝ)+1)) := by ring
    rw [he,div_lt_iff₀ (by positivity)]
    nlinarith only [hx,mul_nonneg hx.le (Nat.cast_nonneg K : (0:ℝ)≤K)]
  have hPow := eventual_const_rpow_absorption (c:=(9:ℝ)^K) hLt
  filter_upwards [hPow,eventually_ge_atTop (1:ℕ)] with n hPow hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := zero_lt_one.trans_le hn1
  have hOne : 1≤(n:ℝ)^a := Real.one_le_rpow hn1 ha.le
  have hCeil := Nat.ceil_lt_add_one (Real.rpow_nonneg hn0.le a)
  have hB : (((⌈(n:ℝ)^a⌉₊:ℕ):ℝ)*2+5)≤9*(n:ℝ)^a := by
    linarith only [hCeil,hOne]
  refine (pow_le_pow_left₀ (by positivity) hB K).trans ?_
  rw [mul_pow,←Real.rpow_mul_natCast hn0.le]
  exact hPow

#print axioms forest_width_all_polynomials
end
end JSP960.CriticalQuery.Predictable
