module

public import NorthBatch
@[expose] public section

namespace Response.SATSign.Middle.NorthFinite.Pack
open Finset
set_option exponentiation.threshold 2000
set_option maxHeartbeats 600000

theorem digit_reduce {B x y i : ℕ} (he : x % B^(i+1) = y % B^(i+1)) :
    digit B x i = digit B y i := by
  rw [pow_succ] at he
  exact (Nat.mod_mul_right_div_self x (B^i) B).symm.trans
    ((congrArg (fun z => z/B^i) he).trans (Nat.mod_mul_right_div_self y (B^i) B))

theorem digit_product {B x y i K : ℕ} (hB : 0 < B)
    (hprod : ∀ j < i+1, ∀ l < i+1, digit B x j * digit B y l ≤ K)
    (hcap : (i+1)^2 * K < B) :
    digit B (x*y) i = ∑ j ∈ range (i+1), digit B x j * digit B y (i-j) := by
  let a : Fin (i+1) → ℕ := fun j => digit B x j.val
  let b : Fin (i+1) → ℕ := fun j => digit B y (i-j.val)
  have h := middle_digit_dot hB a b
    (fun j l => hprod _ j.isLt (i-l.val) (by omega)) hcap
  unfold a b at h
  rw [pack_digits_mod hB,pack_reverse_digits_mod hB] at h
  have hd : digit B (x*y) i = digit B ((x%B^(i+1))*(y%B^(i+1))) i :=
    digit_reduce (Nat.mul_mod x y _)
  rw [hd,h,←Fin.sum_univ_eq_sum_range] 

abbrev K58 : ℕ := 2^58
abbrev M144 : ℕ := 2^144

def roundPacket (x n : ℕ) : ℕ :=
  (x >>> 58) &&& Batch.mask M144 (2*K58-1) n

theorem digit_round {x n i : ℕ} (hi : i < n)
    (hx : digit M144 x i ≤ K58^2) :
    digit M144 (roundPacket x n) i = digit M144 x i / K58 := by
  rw [roundPacket,Batch.digit_and,Batch.mask_digit (by decide +kernel)
    (by decide +kernel) hi,show 2*K58=2^59 by decide +kernel,Nat.and_two_pow_sub_one_eq_mod]
  have hh : digit M144 x i / K58 < 2^59 :=
    (Nat.div_le_div_right hx).trans_lt (by decide +kernel)
  conv_rhs => rw [←Nat.mod_eq_of_lt hh]
  unfold digit
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,mul_comm (2^58),←Nat.div_div_eq_div_mul]
  have hmod : ∀ y : ℕ, y % M144 % (K58*2^59) = y % (K58*2^59) :=
    fun y => Nat.mod_mod_of_dvd _ (by decide +kernel)
  rw [Nat.mod_mod_of_dvd _ (show 2^59 ∣ M144 by decide +kernel)]
  conv_rhs => rw [←Nat.mod_mul_right_div_self,hmod,Nat.mod_mul_right_div_self]

theorem digit_update {x y n i : ℕ} (hn : n ≤ 98) (hi : i < n)
    (hx : ∀ j < n, digit M144 x j ≤ K58)
    (hy : ∀ j < n, digit M144 y j ≤ K58)
    (hs : ∑ j ∈ range n, digit M144 x j ≤ K58) :
    digit M144 (roundPacket (x*y) n) i =
      (∑ j ∈ range (i+1),digit M144 x j * digit M144 y (i-j))/K58 := by
  have he := digit_product (show 0 < M144 by decide +kernel)
    (x:=x) (y:=y) (i:=i) (K:=K58*K58)
    (fun j hj l hl => Nat.mul_le_mul (hx j (by omega)) (hy l (by omega)))
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (show i+1 ≤ 98 by omega) 2)).trans_lt (by decide +kernel))
  rw [digit_round hi,he]
  rw [he,sq]
  calc
    _ ≤ ∑ j ∈ range (i+1),digit M144 x j * K58 := sum_le_sum (fun j _ =>
      Nat.mul_le_mul_left _ (hy _ (by omega)))
    _ ≤ K58*K58 := by
      rw [←sum_mul]
      exact Nat.mul_le_mul_right _ ((sum_le_sum_of_subset (range_mono hi)).trans hs)

#print axioms digit_product
#print axioms digit_update
end Response.SATSign.Middle.NorthFinite.Pack
