module

public import Response.Regular.Residue
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular
variable {X J : Type} [Fintype X]

def rawCount (p : X → ℝ) (N m : ℕ) (x : X) :=
  2*(halfRound p N x - halfRound p m x)

omit [Fintype X] in
theorem half_mono {p : X → ℝ} (nn : ∀ x, 0 ≤ p x) {N m : ℕ} (h : m ≤ N) (x : X) :
    halfRound p m x ≤ halfRound p N x :=
  Nat.floor_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (nn x)) (by norm_num))

theorem raw_balance {A : J → X → ℤ} {p : X → ℝ} (nn : ∀ x, 0 ≤ p x)
    {N m : ℕ} (h : m ≤ N) (e : residue A p m = residue A p N) (j : J) :
    ∑ x, (rawCount p N m x:ℤ)*A j x = 0 := by
  unfold rawCount
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (half_mono nn h _),mul_assoc,
    ← mul_sum,sub_mul,sum_sub_distrib]
  change 2 * (residue A p N j - residue A p m j) = 0
  rw [e,sub_self,mul_zero]

theorem raw_bounds {p : X → ℝ} (nn : ∀ x, 0 ≤ p x) (unit : ∑ x, p x = 1)
    {N m : ℕ} (h : m ≤ N) (x : X) :
    (rawCount p N m x:ℝ) ≤ N*p x ∧ N*p x - rawCount p N m x ≤ m+2 := by
  have n := nn x
  have le : p x ≤ 1 := (single_le_sum (s:=univ) (f:=p) (fun i _ => nn i)
    (mem_univ x)).trans_eq unit
  unfold rawCount
  rw [Nat.cast_mul,Nat.cast_sub (half_mono nn h x),Nat.cast_ofNat]
  unfold halfRound
  constructor
  · linarith only [Nat.floor_le (show 0 ≤ N*p x/2 by positivity),
      Nat.cast_nonneg (α:=ℝ) ⌊m*p x/2⌋₊]
  · linarith only [Nat.lt_floor_add_one (N*p x/2),
      Nat.floor_le (show 0 ≤ m*p x/2 by positivity),
      mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℝ) m)]

theorem raw_total {p : X → ℝ} (nn : ∀ x, 0 ≤ p x) (unit : ∑ x, p x = 1)
    {N m : ℕ} (h : m ≤ N) :
    (∑ x, rawCount p N m x) ≤ N ∧
      (N:ℝ) - ∑ x, (rawCount p N m x:ℝ) ≤ Fintype.card X * ((m:ℝ)+2) := by
  have g := sum_le_sum (s:=univ) fun x _ => (raw_bounds nn unit h x).1
  have f := sum_le_sum (s:=univ) fun x _ => (raw_bounds nn unit h x).2
  rw [← mul_sum,unit,mul_one] at g
  rw [sum_sub_distrib,← mul_sum,unit,mul_one,sum_const,nsmul_eq_mul,card_univ] at f
  exact ⟨by exact_mod_cast g,f⟩

end Response.Regular
