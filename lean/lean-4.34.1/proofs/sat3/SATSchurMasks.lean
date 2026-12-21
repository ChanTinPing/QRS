module

public import SATSchurBits
@[expose] public section
open scoped Classical

/-! Finite masks for a two-dimensional array with either axis contiguous.
The strides are swapped after a subdivision, without moving the data. -/
namespace Response.SATSign.SchurBits
variable {w i j x y n m a b : ℕ}

def index (a b i j : ℕ) := i*a + j*b

def Layout (n m a b : ℕ) := ∀ i ≤ n, ∀ j ≤ m, ∀ k ≤ n, ∀ l ≤ m,
  index a b i j = index a b k l → i = k ∧ j = l

theorem row_layout (n m : ℕ) : Layout n m (m+1) 1 := by
  intro i _ j hj k _ l hl he
  simp only [index,mul_one] at he
  have h : i = k := by
    rcases lt_trichotomy i k with h|h|h
    · have hc := Nat.mul_le_mul_right (m+1) (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at hc
      omega
    · exact h
    · have hc := Nat.mul_le_mul_right (m+1) (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at hc
      omega
  subst i
  exact ⟨rfl,Nat.add_left_cancel he⟩

theorem Layout.swap (h : Layout n m a b) : Layout m n b a := by
  intro i hi j hj k hk l hl he
  exact (h j hj i hi l hl k hk (by simpa only [index,add_comm] using he)).symm

def strideMask (w b v : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (v <<< offset w (k*b)) ||| strideMask w b v k

def sheet (w n m a b v : ℕ) := strideMask w a (strideMask w b v (m+1)) (n+1)

theorem get_small {v : ℕ} (hv : v < base w) (i : ℕ) :
    get w i v = if i = 0 then v else 0 := by
  cases i with
  | zero => simp [get,offset,Nat.mod_eq_of_lt hv]
  | succ i =>
    have hh : step w ≤ offset w (i+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have ht := hv.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hh)
    simp only [get,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt ht,Nat.zero_mod,Nat.succ_ne_zero,
      ite_false]

theorem shifted_get (w i j v : ℕ) :
    get w i (v <<< offset w j) = if j ≤ i then get w (i-j) v else 0 := by
  rcases le_or_gt j i with h|h
  · rw [ite_eq_left h]
    exact (congrArg (fun k => get w k (v <<< offset w j)) (Nat.sub_add_cancel h).symm).trans
      (get_up w (i-j) j v)
  · rw [ite_eq_right (Nat.not_le.mpr h),get_up_low v h]

theorem get_mask {v : ℕ} (hv : v < base w) (b d i : ℕ) :
    get w i (strideMask w b v d) = if ∃ k < d, i = k*b then v else 0 := by
  classical
  induction d with
  | zero => simp [strideMask,get_zero]
  | succ d ih =>
    rw [strideMask,get_or,ih,shifted_get,get_small hv]
    have hh : (∃ k < d+1, i = k*b) ↔ i = d*b ∨ ∃ k < d, i = k*b := by
      constructor
      · rintro ⟨k,hk,rfl⟩
        rcases (Nat.le_of_lt_succ hk).eq_or_lt with h|h
        · exact Or.inl (by rw [h])
        · exact Or.inr ⟨k,h,rfl⟩
      · rintro (h|⟨k,hk,h⟩)
        · exact ⟨d,by omega,h⟩
        · exact ⟨k,by omega,h⟩
    by_cases h : i = d*b
    · subst i
      rw [ite_eq_left le_rfl,Nat.sub_self,ite_eq_left rfl,ite_eq_left (hh.mpr (Or.inl rfl))]
      split <;> simp
    · have he : (if d*b ≤ i then if i-d*b = 0 then v else 0 else 0) = 0 := by
        split <;> [rw [ite_eq_right (by omega)]; rfl]
      rw [he,Nat.zero_or]
      simp only [hh,h,false_or]

theorem get_sheet {v : ℕ} (hv : v < base w) (n m a b i : ℕ) :
    get w i (sheet w n m a b v) =
      if ∃ k ≤ n, ∃ l ≤ m, i = index a b k l then v else 0 := by
  let M := strideMask w b v (m+1)
  have h (k : ℕ) : get w i (M <<< offset w (k*a)) =
      if ∃ l ≤ m, i = index a b k l then v else 0 := by
    rw [shifted_get]
    unfold M
    rw [get_mask hv]
    split
    next hk =>
      apply if_congr _ rfl rfl
      constructor
      · rintro ⟨l,hl,he⟩
        exact ⟨l,by omega,by unfold index; omega⟩
      · rintro ⟨l,hl,he⟩
        exact ⟨l,by omega,by unfold index at he; omega⟩
    next hk =>
      symm
      apply ite_eq_right
      rintro ⟨l,_,he⟩
      unfold index at he
      omega
  unfold sheet
  induction n with
  | zero =>
    rw [strideMask,get_or,h,strideMask,get_zero,Nat.or_zero]
    simp
  | succ n ih =>
    rw [strideMask,get_or,h,ih]
    have hh : (∃ k ≤ n+1, ∃ l ≤ m, i = index a b k l) ↔
        (∃ l ≤ m, i = index a b (n+1) l) ∨ ∃ k ≤ n, ∃ l ≤ m, i = index a b k l := by
      constructor
      · rintro ⟨k,hk,hk'⟩
        rcases hk.eq_or_lt with h₁|h₁
        · exact Or.inl (h₁ ▸ hk')
        · exact Or.inr ⟨k,by omega,hk'⟩
      · rintro (h₁|⟨k,hk,hk'⟩)
        · exact ⟨n+1,le_rfl,h₁⟩
        · exact ⟨k,by omega,hk'⟩
    simp only [hh]
    split <;> split <;> simp_all only [true_or,false_or,ite_true,ite_false,
      Nat.or_self,Nat.or_zero,Nat.zero_or]

theorem get_sheet_at {v : ℕ} (hv : v < base w) (hi : i ≤ n) (hj : j ≤ m) (a b : ℕ) :
    get w (index a b i j) (sheet w n m a b v) = v := by
  rw [get_sheet hv,ite_eq_left (show ∃ k ≤ n, ∃ l ≤ m, index a b i j = index a b k l from
    ⟨i,hi,j,hj,rfl⟩)]

theorem safe_sheet {v : ℕ} (hv : v < 2^w) (n m a b : ℕ) :
    Safe w (sheet w n m a b v) := by
  intro k
  rw [get_sheet (hv.trans_le (by rw [base_eq]; omega))]
  split <;> [exact hv; positivity]

end Response.SATSign.SchurBits
