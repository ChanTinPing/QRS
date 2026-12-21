module

public import SATSchurSubdivision
public import SATNullBernsteinTableCheck
@[expose] public section

/-! The packed certificate implies the original integer rectangle check,
including for nodes whose proof stops before the maximum depth. -/
namespace Response.SATSign.SchurBits
variable {w i j x y n m a b : ℕ}
variable {k : ℕ}

def signMask (w n m a b : ℕ) := sheet w n m a b (bias w)
def positive (w n m a b x : ℕ) :=
  let mask := signMask w n m a b
  x &&& mask == mask

theorem bias_lt (hw : 0 < w) : bias w < 2^w :=
  Nat.pow_lt_pow_right (by decide) (by omega : w-1 < w)

theorem positive_read (hw : 0 < w) (h : positive w n m a b x = true)
    (hi : i ≤ n) (hj : j ≤ m) : 0 ≤ read w a b x i j := by
  have hu := bias_lt hw
  have hl : bias w < base w := by rw [base_eq]; omega
  have he := congrArg (get w (index a b i j)) (eq_of_beq h)
  rw [get_and,signMask,get_sheet_at hl hi hj] at he
  have ha := congrArg (· % 2^w) he
  rw [Nat.and_mod_two_pow,Nat.mod_eq_of_lt hu] at ha
  have hbound : bias w ≤ digit w (index a b i j) x := ha.symm.le.trans Nat.and_le_left
  exact sub_nonneg.mpr (by exact_mod_cast hbound)

def check : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,w,n,m,a,b,x => positive w n m a b x
  | d+1,w,n,m,a,b,x => positive w n m a b x ||
      (check d w m n b a (child true w n m a b x) &&
       check d w m n b a (child false w n m a b x))

def Matches (w n m a b x : ℕ) (tab : List (List ℤ)) :=
  ∀ i ≤ n, ∀ j ≤ m, read w a b x i j = nullRectCoeff tab i j

variable {tab : List (List ℤ)} {d : ℕ}

theorem Matches.nonneg (ht : Matches w n m a b x tab) (hw : 0 < w)
    (h : positive w n m a b x = true) : rectCoeffsNonneg n m (nullRectCoeff tab) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  have hi' : i ≤ n := Nat.le_of_lt_succ (List.mem_range.mp hi)
  have hj' : j ≤ m := Nat.le_of_lt_succ (List.mem_range.mp hj)
  exact decide_eq_true ((positive_read hw h hi' hj').trans_eq (ht i hi' j hj'))

theorem Matches.left (ht : Matches w n m a b x tab) (L : Layout n m a b) :
    Matches w m n b a (child true w n m a b x) (nullRectLeftTable n m tab) := by
  intro j hj i hi
  rw [read_left L w x hi hj,nullRectLeftTable_getD n m tab hi hj]
  exact casteljauInt_congr fun l hl => ht l (hl.trans hi) j hj

theorem Matches.right (ht : Matches w n m a b x tab) (L : Layout n m a b) :
    Matches w m n b a (child false w n m a b x) (nullRectRightTable n m tab) := by
  intro j hj i hi
  rw [read_right L w x hi hj,nullRectRightTable_getD n m tab hi hj]
  exact casteljauInt_congr fun l hl => ht (i+l) (by omega) j hj

theorem sound (hw : 0 < w) (L : Layout n m a b) (ht : Matches w n m a b x tab)
    (h : check d w n m a b x = true) : schurBernsteinTableCheck d n m tab = true := by
  induction d generalizing n m a b x tab with
  | zero => exact ht.nonneg hw (by simpa only [check] using h)
  | succ d ih =>
    rw [check,Bool.or_eq_true,Bool.and_eq_true] at h
    rw [schurBernsteinTableCheck]
    rcases h with h|⟨hl,hr⟩
    · rw [ite_eq_left (ht.nonneg hw h)]
    · split
      · rfl
      · rw [ih L.swap (ht.left L) hl,ih L.swap (ht.right L) hr]
        rfl

end Response.SATSign.SchurBits
