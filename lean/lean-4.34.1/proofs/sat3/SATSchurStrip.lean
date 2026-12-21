module

public import SATSchurMasks
@[expose] public section

/-! Project onto one row of the strided grid. Both orientations share
the same proof, including the case when a grid has a single column. -/
namespace Response.SATSign.SchurBits
variable {w i j x y n m a b : ℕ}

def stripe (w m a b k : ℕ) := strideMask w b (base w - 1) (m+1) <<< offset w (k*a)

variable {k : ℕ}

theorem stripe_get (L : Layout n m a b) (w : ℕ) (hi : i ≤ n) (hj : j ≤ m) (hk : k ≤ n) :
    get w (index a b i j) (stripe w m a b k) = if i = k then base w - 1 else 0 := by
  rw [stripe,shifted_get,get_mask (Nat.sub_lt (base_pos w) (by decide))]
  by_cases he : i = k
  · subst k
    have hl : i*a ≤ index a b i j := Nat.le_add_right _ _
    rw [ite_eq_left hl,ite_eq_left rfl]
    exact ite_eq_left ⟨j,by omega,by simp [index]⟩
  · rw [ite_eq_right he]
    split
    next h =>
      apply ite_eq_right
      rintro ⟨l,hl,heq⟩
      have hh : index a b i j = index a b k l := by
        rw [show index a b k l = k*a+l*b from rfl,← heq,Nat.add_sub_of_le h]
      exact he (L i hi j hj k hk l (by omega) hh).1
    next => rfl

theorem keep (L : Layout n m a b) (w x : ℕ) (hi : i ≤ n) (hj : j ≤ m) (hk : k ≤ n) :
    get w (index a b i j) (x &&& stripe w m a b k) =
      if i = k then get w (index a b i j) x else 0 := by
  rw [get_and,stripe_get L w hi hj hk]
  split
  · rw [base,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (get_lt _ _ _)
  · simp

theorem copy_first (L : Layout n m a b) (w x : ℕ) (hi : i ≤ n) (hj : j ≤ m) (hk : k ≤ n) :
    get w (index a b i j) ((x <<< offset w (k*a)) &&& stripe w m a b k) =
      if i = k then get w (index a b 0 j) x else 0 := by
  rw [keep L w _ hi hj hk]
  split
  next h =>
    subst k
    rw [show index a b i j = index a b 0 j+i*a by simp [index,add_comm],get_up]
  next => rfl

def lowMask (w n m a b : ℕ) := sheet w n m a b (2^w - 1)

theorem safe_low (w n m a b : ℕ) : Safe w (lowMask w n m a b) :=
  safe_sheet (Nat.sub_lt (by positivity) (by decide)) n m a b

theorem low_get (w a b : ℕ) (hi : i ≤ n) (hj : j ≤ m) :
    get w (index a b i j) (lowMask w n m a b) = 2^w - 1 := by
  have hp : 0 < 2^w := by positivity
  exact get_sheet_at (by rw [base_eq]; omega) hi hj a b

end Response.SATSign.SchurBits
