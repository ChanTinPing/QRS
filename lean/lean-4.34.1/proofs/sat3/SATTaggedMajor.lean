module

public import SATTaggedTerms
@[expose] public section

/-! Certified weight of the auxiliary polynomial: sum of individually
rounded-up column prices, not a maximization over mesh points. -/
noncomputable section
namespace Response.SATSign.Tagged.Packing
open Set Finset

def fractionSum : Nat → List Nat → Nat
  | _, [] => 0
  | j, v::L => divup v j + fractionSum (j+1) L

theorem fraction_bound (L : List Nat) (k : Nat) (hk : 0 < k) :
    (∑ i ∈ range L.length, coeff L i/((i:ℝ)+k)) ≤ (fractionSum k L:ℝ) := by
  induction L generalizing k with
  | nil => simp [fractionSum]
  | cons a L ih =>
    rw [fractionSum,Nat.cast_add,List.length_cons,sum_range_succ',add_comm (↑(divup _ _) : ℝ)]
    refine add_le_add ?_ ?_
    · refine le_trans (le_of_eq ?_) (ih (k+1) (by omega))
      refine sum_congr rfl fun j _ => ?_
      rw [show coeff (a::L) (j+1) = coeff L j by rfl]
      push_cast
      ring
    · have h := rd_hi hk a 1
      rw [Nat.cast_one,mul_one,rd,ite_eq_left rfl,Nat.mul_one] at h
      rw [show coeff (a::L) 0 = a by rfl,Nat.cast_zero,zero_add]
      exact h

theorem major {B : List Nat} {S D Q m r : Nat}
    (hS : 0 < S) (hQ : 0 < Q) (hl : B.length = r)
    (hm : D*fractionSum 2 B ≤ Q*m) :
    (∑ i ∈ range r, column B ((D:ℝ)/Q) S i/((i:ℝ)+2)) ≤ (m:ℝ)/S := by
  have h := fraction_bound B 2 (by decide)
  rw [hl,Nat.cast_ofNat] at h
  have he : (∑ i ∈ range r, column B ((D:ℝ)/Q) S i/((i:ℝ)+2)) =
      (D:ℝ)/Q/S * ∑ i ∈ range r, coeff B i/((i:ℝ)+2) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold column
    ring
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_left h (by positivity)) ?_
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hm
  simp only [Nat.cast_mul] at hh
  field_simp
  linarith only [hh]

#print axioms major
end Response.SATSign.Tagged.Packing
