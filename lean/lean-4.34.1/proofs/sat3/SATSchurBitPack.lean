module

public import SATSchurBitCheck
@[expose] public section

/-! From a checked rectangular table of signed integers to one natural
number. Each row has the same stride and the width is certified. -/
namespace Response.SATSign.SchurBits
variable {w i j x y n m a b : ℕ}
variable {k : ℕ}

def chunk (w n x y : ℕ) := (x % (1 <<< offset w n)) ||| (y <<< offset w n)

theorem low_chunk (w x y : ℕ) (hi : i < n) :
    get w i (chunk w n x y) = get w i x := by
  have he : offset w (i+1) = offset w i + step w := by simp [offset,mul_add]
  have hl : offset w i + step w ≤ offset w n := by
    rw [← he]; exact Nat.mul_le_mul_left _ hi
  rw [chunk,get_or,get_up_low y hi,Nat.or_zero,Nat.shiftLeft_eq,one_mul,get,get,
    Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,base,← Nat.mod_mul_right_div_self,
    ← Nat.mod_mul_right_div_self,← pow_add,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hl)]

theorem high_chunk (w n i x y : ℕ) :
    get w (i+n) (chunk w n x y) = get w i y := by
  rw [chunk,get_or,get_up,Nat.shiftLeft_eq,one_mul]
  have h : x % 2^offset w n < 2^offset w (i+n) :=
    (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))
  rw [get,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt h,Nat.zero_mod,Nat.zero_or]

def fits (w : ℕ) (z : ℤ) := decide (0 ≤ z + bias w ∧ z + bias w < (2:ℤ)^w)

def encode (w : ℕ) : List ℤ → ℕ
  | [] => 0
  | z::zs => chunk w 1 (z+bias w).toNat (encode w zs)

theorem encode_get {zs : List ℤ} (h : zs.all (fits w) = true) (hi : i < zs.length) :
    (digit w i (encode w zs) : ℤ) - bias w = zs.getD i 0 := by
  induction zs generalizing i with
  | nil => simp at hi
  | cons z zs ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    cases i with
    | zero =>
      have hu := of_decide_eq_true h.1
      have hp : (z+bias w).toNat < 2^w := by
        have hn := hu.2
        rw [← Int.ofNat_lt,Int.toNat_of_nonneg hu.1]
        exact_mod_cast hn
      have hb : (z+bias w).toNat < base w := by rw [base_eq]; omega
      rw [digit,encode,low_chunk w _ _ (by decide : 0 < 1),get_small hb,ite_eq_left rfl,
        Nat.mod_eq_of_lt hp,Int.toNat_of_nonneg hu.1,List.getD_cons_zero]
      omega
    | succ i =>
      rw [List.getD_cons_succ,digit,encode,high_chunk]
      exact ih h.2 (by simpa using hi)

def pack (w m : ℕ) : List (List ℤ) → ℕ
  | [] => 0
  | r::rs => chunk w (m+1) (encode w r) (pack w m rs)

theorem pack_get (w : ℕ) {rs : List (List ℤ)} (hi : i < rs.length) (hj : j ≤ m) :
    get w (index (m+1) 1 i j) (pack w m rs) = get w j (encode w (rs.getD i [])) := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [index,zero_mul,zero_add,mul_one,pack,List.getD_cons_zero]
      exact low_chunk w _ _ (Nat.lt_succ_of_le hj)
    | succ i =>
      have he : index (m+1) 1 (i+1) j = index (m+1) 1 i j + (m+1) := by
        simp only [index,Nat.succ_mul]; omega
      rw [he,pack,high_chunk,List.getD_cons_succ]
      exact ih (by simpa using hi)

def ready (w n m : ℕ) (rs : List (List ℤ)) :=
  decide (rs.length = n+1) && rs.all fun r => decide (r.length = m+1) && r.all (fits w)

theorem ready_matches {rs : List (List ℤ)} (h : ready w n m rs = true) :
    Matches w n m (m+1) 1 (pack w m rs) rs := by
  rw [ready,Bool.and_eq_true] at h
  intro i hi j hj
  have hl : i < rs.length := by rw [of_decide_eq_true h.1]; omega
  have hr := List.all_eq_true.mp h.2 (rs.getD i [])
    (by rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem hl)
  rw [Bool.and_eq_true] at hr
  rw [read,digit,pack_get w hl hj]
  exact encode_get hr.2 (by rw [of_decide_eq_true hr.1]; omega)

end Response.SATSign.SchurBits
