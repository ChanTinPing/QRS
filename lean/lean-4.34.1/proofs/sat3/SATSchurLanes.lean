module

public import SATSchurStrip
public import SATNullCasteljauTable
@[expose] public section

/-! Signed decoding uses a fixed bias. The integer average uses floor
division even when a Bernstein coefficient is negative. -/
namespace Response.SATSign.SchurBits
variable {w i j x y n m a b : ℕ}
variable {k : ℕ}

def bias (w : ℕ) := 2^(w-1)
def digit (w i x : ℕ) := get w i x % 2^w
def read (w a b x i j : ℕ) : ℤ := (digit w (index a b i j) x : ℤ) - bias w
def blend (w a mask x : ℕ) :=
  let z := x &&& mask
  avg mask z (z >>> offset w a)

theorem safe_clip {mask : ℕ} (hm : Safe w mask) (x : ℕ) : Safe w (x &&& mask) := by
  intro l
  rw [get_and]
  exact Nat.and_le_right.trans_lt (hm l)

theorem clip_get (w a b x : ℕ) (hi : i ≤ n) (hj : j ≤ m) :
    get w (index a b i j) (x &&& lowMask w n m a b) = digit w (index a b i j) x := by
  rw [get_and,low_get w a b hi hj,Nat.and_two_pow_sub_one_eq_mod]
  rfl

theorem digit_blend (w a b x : ℕ) (hi : i < n) (hj : j ≤ m) :
    digit w (index a b i j) (blend w a (lowMask w n m a b) x) =
    (digit w (index a b i j) x + digit w (index a b (i+1) j) x) / 2 := by
  have hs := safe_low w n m a b
  have hz := safe_clip hs x
  rw [digit,blend]
  rw [Nat.mod_eq_of_lt (safe_avg hs _ _ _),get_avg (low_get w a b hi.le hj) hz (hz.down _),
    get_down,show index a b i j + a = index a b (i+1) j by
      simp only [index,Nat.succ_mul]; omega,
    clip_get w a b x hi.le hj,clip_get w a b x hi hj]

theorem read_blend (w a b x : ℕ) (hi : i < n) (hj : j ≤ m) :
    read w a b (blend w a (lowMask w n m a b) x) i j =
      (read w a b x i j + read w a b x (i+1) j)/2 := by
  unfold read
  rw [digit_blend w a b x hi hj]
  omega

def slot (left : Bool) (n i : ℕ) := if left then n-i else i
def start (left : Bool) (i : ℕ) := if left then 0 else i

def pick (left : Bool) (w n m a b k x : ℕ) :=
  let l := slot left n k
  let z := if left then x <<< offset w (l*a) else x
  z &&& stripe w m a b l

theorem pick_get (left : Bool) (L : Layout n m a b) (w x : ℕ)
    (hi : i ≤ n) (hj : j ≤ m) (hk : k ≤ n) :
    get w (index a b i j) (pick left w n m a b k x) =
      if slot left n i = k then get w (index a b (start left i) j) x else 0 := by
  cases left
  · exact keep L w x hi hj hk
  · have he : i = n-k ↔ n-i = k := by omega
    simpa only [pick,slot,start,ite_true,he] using copy_first L w x hi hj (Nat.sub_le n k)

end Response.SATSign.SchurBits
