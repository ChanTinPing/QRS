module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Positivity
@[expose] public section

/-! Natural-number lanes for simultaneous dyadic subdivision of every column. -/
namespace Response.SATSign.SchurBits

def step (w : ℕ) := w+1
def base (w : ℕ) := 2 ^ step w
def offset (w i : ℕ) := step w * i
def get (w i x : ℕ) := (x >>> offset w i) % base w

variable {w i j x y : ℕ}

theorem base_pos (w : ℕ) : 0 < base w := by unfold base; positivity
theorem base_eq (w : ℕ) : base w = 2^w * 2 := pow_succ 2 w

theorem get_lt (w i x : ℕ) : get w i x < base w := Nat.mod_lt _ (base_pos w)

theorem get_and (w i x y : ℕ) : get w i (x &&& y) = get w i x &&& get w i y := by
  rw [get,Nat.shiftRight_and_distrib,base,Nat.and_mod_two_pow]
  rfl

theorem get_or (w i x y : ℕ) : get w i (x ||| y) = get w i x ||| get w i y := by
  rw [get,Nat.shiftRight_or_distrib,base,Nat.or_mod_two_pow]
  rfl

theorem get_down (w i j x : ℕ) : get w i (x >>> offset w j) = get w (i+j) x := by
  simp only [get,offset,mul_add,← Nat.shiftRight_add,add_comm]

theorem get_up (w i j x : ℕ) : get w (i+j) (x <<< offset w j) = get w i x := by
  rw [← get_down,Nat.shiftLeft_shiftRight]

theorem get_zero (w i : ℕ) : get w i 0 = 0 := by simp [get]

theorem get_up_low (x : ℕ) (h : i < j) : get w i (x <<< offset w j) = 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [get,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  have he : offset w (i+1+d) = offset w i + (step w + offset w d) := by
    simp [offset,mul_add,add_assoc]
  rw [he,pow_add,pow_add,← mul_assoc,mul_comm x,mul_assoc,Nat.mul_div_cancel_left _ (by positivity),
    mul_left_comm x,base,Nat.mul_mod_right]

def Safe (w x : ℕ) := ∀ i, get w i x < 2^w

theorem Safe.down (hx : Safe w x) (j : ℕ) : Safe w (x >>> offset w j) := by
  intro i
  rw [get_down]
  exact hx _

theorem high_add (hx : Safe w x) (hy : Safe w y) (i : ℕ) :
    (x+y) >>> offset w i = (x >>> offset w i) + (y >>> offset w i) := by
  induction i with
  | zero => simp [offset]
  | succ i ih =>
    have hs := Nat.add_lt_add (hx i) (hy i)
    change (x >>> offset w i) % base w + (y >>> offset w i) % base w < 2^w + 2^w at hs
    rw [← mul_two,← base_eq] at hs
    rw [show offset w (i+1) = offset w i + step w by simp [offset,mul_add]]
    simp only [Nat.shiftRight_add,ih]
    rw [Nat.shiftRight_eq_div_pow _ (step w),Nat.shiftRight_eq_div_pow _ (step w),
      Nat.shiftRight_eq_div_pow _ (step w)]
    rw [Nat.add_div (by positivity)]
    simp only [base] at hs
    split <;> omega

theorem get_add (hx : Safe w x) (hy : Safe w y) (i : ℕ) :
    get w i (x+y) = get w i x + get w i y := by
  rw [get,high_add hx hy,Nat.add_mod]
  have hs := Nat.add_lt_add (hx i) (hy i)
  rw [← mul_two,← base_eq] at hs
  exact Nat.mod_eq_of_lt hs

def avg (mask x y : ℕ) := ((x+y) >>> 1) &&& mask

theorem safe_avg (hm : Safe w j) (x y : ℕ) : Safe w (avg j x y) := by
  intro i
  rw [avg,get_and]
  exact Nat.and_le_right.trans_lt (hm i)

theorem get_half {mask : ℕ} (hm : get w i mask = 2^w-1) (z : ℕ) :
    get w i ((z >>> 1) &&& mask) = get w i z / 2 := by
  rw [get_and,hm,Nat.and_two_pow_sub_one_eq_mod,get,← Nat.shiftRight_add,
    add_comm 1,Nat.shiftRight_add,Nat.mod_mod_of_dvd _ (show 2^w ∣ base w by
      rw [base_eq]; exact dvd_mul_right _ _),Nat.shiftRight_eq_div_pow _ 1,pow_one,
    get,base_eq,Nat.mod_mul_left_div_self]

theorem get_avg {mask : ℕ} (hm : get w i mask = 2^w-1) (hx : Safe w x) (hy : Safe w y) :
    get w i (avg mask x y) = (get w i x + get w i y) / 2 := by
  rw [avg,get_half hm,get_add hx hy]

end Response.SATSign.SchurBits
