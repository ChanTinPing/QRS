module

public import CriticalQueryActualOldHostLossWitness
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

/-! The explicit finite old-history bill is negligible up to any
late exponent strictly below 4/5, with small power room in local
codegrees and the fixed-degree branching factors. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter
noncomputable section

theorem late_old_overlap_scaled_power
    (R K B E U2 U3 D : ℝ) (a b c δ : ℝ)
    (hR : 1≤R) (hK : 0≤K) (hB : 0≤B) (hE : 0≤E)
    (hU2 : 0≤U2) (hU3 : 0≤U3) (hD : 0≤D)
    (hKa : K≤R^a) (hBb : B≤R^b) (hEc : E≤D*R^(b-1))
    (h2 : U2≤R^c) (h3 : U3≤R^c)
    (hA : 5*a+2*b-4≤ -δ) (hB' : 3*a+2*b+c-3≤ -δ)
    (hC : 2*a+2*b+c-2≤ -δ) :
    (K^5*E^2+K^3*U3*B*E+K^2*U2*B^2)/R^2≤(D^2+D+1)*R^(-δ) := by
  have hr : 0<R := zero_lt_one.trans_le hR
  have hPow (x : ℝ) (k : ℕ) : (R^x)^k=R^(x*(k:ℝ)) := by
    rw [Real.rpow_mul hr.le,Real.rpow_natCast]
  have h1' : (R^a)^5*(D*R^(b-1))^2/R^2=D^2*R^(5*a+2*b-4) := by
    rw [mul_pow,hPow a 5,hPow (b-1) 2]
    push_cast
    conv_rhs => rw [show 5*a+2*b-4=a*5+(b-1)*2-2 by ring,Real.rpow_sub hr,Real.rpow_add hr]
    try rw [Real.rpow_two]
    ring
  have h2' : (R^a)^3*R^c*R^b*(D*R^(b-1))/R^2=D*R^(3*a+2*b+c-3) := by
    rw [hPow a 3]
    push_cast
    conv_rhs => rw [show 3*a+2*b+c-3=a*3+c+b+(b-1)-2 by ring,
      Real.rpow_sub hr,Real.rpow_add hr,Real.rpow_add hr,Real.rpow_add hr]
    try rw [Real.rpow_two]
    ring
  have h3' : (R^a)^2*R^c*(R^b)^2/R^2=R^(2*a+2*b+c-2) := by
    rw [hPow a 2,hPow b 2,←Real.rpow_natCast]
    push_cast
    rw [show 2*a+2*b+c-2=a*2+c+b*2-2 by ring,
      Real.rpow_sub hr,Real.rpow_add hr,Real.rpow_add hr]
  calc
    _ ≤ ((R^a)^5*(D*R^(b-1))^2+(R^a)^3*R^c*R^b*(D*R^(b-1))+
        (R^a)^2*R^c*(R^b)^2)/R^2 := by gcongr
    _ = D^2*R^(5*a+2*b-4)+D*R^(3*a+2*b+c-3)+R^(2*a+2*b+c-2) := by
      rw [add_div,add_div,h1',h2',h3']
    _ ≤ _ := by
      rw [add_mul,add_mul,one_mul]
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR hA) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR hB') hD))
        (Real.rpow_le_rpow_of_exponent_le hR hC)

theorem late_old_overlap_positive_margin (a : ℝ) (ha : a<4/5) :
    ∃ b c δ : ℝ,0<b ∧ 0<c ∧ 0<δ ∧
      5*a+2*b-4≤ -δ ∧ 3*a+2*b+c-3≤ -δ ∧ 2*a+2*b+c-2≤ -δ := by
  refine ⟨(4-5*a)/16,(4-5*a)/16,(4-5*a)/16,?_,?_,?_,?_,?_,?_⟩ <;> linarith

#print axioms late_old_overlap_scaled_power
#print axioms late_old_overlap_positive_margin
end
end JSP960.CriticalQuery.FixedSample
