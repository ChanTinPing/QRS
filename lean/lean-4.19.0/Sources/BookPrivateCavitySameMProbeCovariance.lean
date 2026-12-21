module

public import BookPrivateCavitySameMPositivePinPlacebo
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {I : Type*} [Fintype I]

def blockedPairs (B : I→I→Bool) (i : I) : Finset I := Finset.univ.filter (fun j => B i j=true)

theorem blockedSymmCovNumerator (B : I→I→Bool)
    (hS : ∀ i j,B i j=B j i) (t : ℕ) (hB : ∀ i,(blockedPairs B i).card=t)
    (z : I→ℝ) :
    |∑ i,∑ j, if B i j then z i*z j else 0| ≤ (t : ℝ)*(∑ i,(z i)^2) := by
  let q (i j : I) : ℝ := if B i j then z i*z j else 0
  let qL (i j : I) : ℝ := if B i j then (z i)^2 else 0
  let qR (i j : I) : ℝ := if B i j then (z j)^2 else 0
  have hL : (∑ i,∑ j,qL i j)=(t:ℝ)*(∑ i,(z i)^2) := by
    unfold qL
    simp_rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    change (∑ i, ((blockedPairs B i).card : ℝ)*(z i)^2) = _
    simp_rw [hB,Finset.mul_sum]
  have hR : (∑ i,∑ j,qR i j)=(t:ℝ)*(∑ i,(z i)^2) := by
    rw [Finset.sum_comm]
    apply Eq.trans _ hL
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp [qL,qR,hS i j]
  have hpt (i j : I) : |q i j| ≤ (qL i j+qR i j)/2 := by
    by_cases h : B i j=true
    · simp only [q,qL,qR,h,if_true,abs_mul]
      nlinarith [sq_nonneg (|z i|-|z j|),sq_abs (z i),sq_abs (z j)]
    · simp [q,qL,qR,h]
  change |∑ i,∑ j,q i j| ≤ _
  calc
    _ ≤ ∑ i,|∑ j,q i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,∑ j,|q i j| := Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,∑ j,(qL i j+qR i j)/2 := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
    _ = _ := by
      simp_rw [←Finset.sum_div,Finset.sum_add_distrib]
      rw [hL,hR]
      ring

theorem allowedSymmCovNumerator_of_centered (B : I→I→Bool)
    (hS : ∀ i j,B i j=B j i) (t : ℕ) (hB : ∀ i,(blockedPairs B i).card=t)
    (z : I→ℝ) (hz : (∑ i,z i)=0) :
    |∑ i,∑ j, if !B i j then z i*z j else 0| ≤ (t : ℝ)*(∑ i,(z i)^2) := by
  have ht : (∑ i,∑ j,z i*z j)=0 := by
    simp_rw [←Finset.mul_sum,←Finset.sum_mul,hz,mul_zero]
  have hp (i j : I) : z i*z j =
    (if B i j then z i*z j else 0)+(if !B i j then z i*z j else 0) := by
    cases h : B i j <;> simp [h]
  have he : (∑ i,∑ j,z i*z j) = ∑ i,∑ j,
      ((if B i j then z i*z j else 0)+(if !B i j then z i*z j else 0)) :=
    Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hp i j))
  rw [he] at ht
  simp_rw [Finset.sum_add_distrib] at ht
  rw [show (∑ i,∑ j,if !B i j then z i*z j else 0)=-(∑ i,∑ j,if B i j then z i*z j else 0) by linarith,
    abs_neg]
  exact blockedSymmCovNumerator B hS t hB z

end JSP960.BookPrivateCavity.SameM
