module

public import TrueFourCycleIndependentOffFreshTipCount
public import BookPrivateCavitySameMStaticTrueDegreeGateHostNativeCoefficient
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

/-- Uniform relative coefficient price within one exact short local
roster. No replacement of its count by the long mean is performed. -/
theorem off_fresh_short_signed_payment {I : Type*}
    (S : Finset I) (C : I→ℝ) (sign w η : ℝ)
    (hPrice : ∀ i∈S, |C i-sign*w|≤η*w) :
    |(∑ i∈S,C i)-sign*w*(S.card:ℝ)|≤η*w*(S.card:ℝ) := by
  have h : (∑ i∈S,C i)-sign*w*(S.card:ℝ)=∑ i∈S,(C i-sign*w) := by
    rw [sum_sub_distrib]
    simp [mul_comm]
  rw [h]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hPrice).trans_eq (by simp [mul_comm]))

/-- On a long calibrated cell, factor the common signed coefficient
only after paying the geometric relative error for that same ordered
split. Weight w can be the native shared-once fork mass times root Q;
the sign is not discarded from the leading term. -/
theorem off_fresh_long_signed_payment {I : Type*}
    (S : Finset I) (C : I→ℝ) (sign w A η γ : ℝ)
    (hSign : |sign|=1) (hw : 0≤w) (hη : 0≤η)
    (hCount : |(S.card:ℝ)-A|≤γ*A)
    (hPrice : ∀ i∈S, |C i-sign*w|≤η*w) :
    |(∑ i∈S,C i)-sign*w*A|≤w*A*(γ+η*(1+γ)) := by
  have hS : (S.card:ℝ)≤(1+γ)*A := by
    linarith [(abs_le.mp hCount).2]
  calc
    _ ≤ |(∑ i∈S,C i)-sign*w*(S.card:ℝ)|+|sign*w*(S.card:ℝ)-sign*w*A| :=
      abs_sub_le _ _ _
    _ ≤ η*w*(S.card:ℝ)+w*(γ*A) := by
      apply add_le_add (off_fresh_short_signed_payment S C sign w η hPrice)
      rw [←mul_sub,abs_mul,abs_mul,hSign,one_mul,abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left hCount hw
    _ ≤ _ := by
      have H := mul_le_mul_of_nonneg_left hS (mul_nonneg hη hw)
      calc
        _ ≤ η*w*((1+γ)*A)+w*(γ*A) := add_le_add_right H _
        _ = _ := by ring

#print axioms off_fresh_short_signed_payment
#print axioms off_fresh_long_signed_payment
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
