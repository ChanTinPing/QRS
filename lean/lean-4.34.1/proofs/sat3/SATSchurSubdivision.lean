module

public import SATSchurLanes
@[expose] public section

/-! Read the two boundary paths from one direction of the array. The
depth is the number of successive averages below the selected slot. -/
namespace Response.SATSign.SchurBits
variable {w i j x y n m a b : ℕ}
variable {k : ℕ}

def run (left : Bool) (w n m a b mask : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, x => pick left w n m a b d x ||| run left w n m a b mask d (blend w a mask x)

def child (left : Bool) (w n m a b x : ℕ) :=
  run left w n m a b (lowMask w n m a b) (n+1) x

theorem slot_le (left : Bool) (hi : i ≤ n) : slot left n i ≤ n := by
  cases left <;> simp [slot,hi]

theorem start_add (left : Bool) (hi : i ≤ n) : start left i + (n-slot left n i) ≤ n := by
  cases left <;> simp [start,slot]
  omega

theorem run_miss (left : Bool) (L : Layout n m a b) (w mask : ℕ)
    (hi : i ≤ n) (hj : j ≤ m) (hd : k ≤ slot left n i) (x : ℕ) :
    get w (index a b i j) (run left w n m a b mask k x) = 0 := by
  induction k generalizing x with
  | zero => rw [run,get_zero]
  | succ k ih =>
    have hu := slot_le left hi
    rw [run,get_or,pick_get left L w x hi hj (by omega : k ≤ n),ite_eq_right (by omega),
      ih (by omega),Nat.zero_or]

theorem run_read (left : Bool) (L : Layout n m a b) (w : ℕ)
    (hi : i ≤ n) (hj : j ≤ m) (hk : k ≤ n) (hd : slot left n i ≤ k) (x : ℕ) :
    read w a b (run left w n m a b (lowMask w n m a b) (k+1) x) i j =
      casteljauInt (k-slot left n i) (fun l => read w a b x (start left i+l) j) := by
  induction k, hd using Nat.le_induction generalizing x with
  | base =>
    unfold read digit
    rw [run,get_or,pick_get left L w x hi hj hk,ite_eq_left rfl,
      run_miss left L w _ hi hj le_rfl,Nat.or_zero,Nat.sub_self,casteljauInt,Nat.add_zero]
  | succ k h ih =>
    have ht : get w (index a b i j) (pick left w n m a b (k+1) x) = 0 := by
      rw [pick_get left L w x hi hj hk,ite_eq_right (by omega)]
    have he : read w a b (run left w n m a b (lowMask w n m a b) (k+1+1) x) i j =
        read w a b (run left w n m a b (lowMask w n m a b) (k+1)
          (blend w a (lowMask w n m a b) x)) i j := by
      unfold read digit
      rw [run,get_or,ht,Nat.zero_or]
    rw [he,ih (by omega),Nat.succ_sub h,casteljauInt]
    apply casteljauInt_congr
    intro l hl
    have ha := start_add left hi
    rw [read_blend w a b x (by omega : start left i+l < n) hj, Nat.add_assoc]

theorem read_left (L : Layout n m a b) (w x : ℕ) (hi : i ≤ n) (hj : j ≤ m) :
    read w b a (child true w n m a b x) j i = casteljauInt i (fun l => read w a b x l j) := by
  have he : index b a j i = index a b i j := Nat.add_comm _ _
  have ht := run_read true L w hi hj le_rfl (slot_le true hi) x
  simpa only [child,read,he,slot,start,ite_true,Nat.sub_sub_self hi,Nat.zero_add] using ht

theorem read_right (L : Layout n m a b) (w x : ℕ) (hi : i ≤ n) (hj : j ≤ m) :
    read w b a (child false w n m a b x) j i = casteljauInt (n-i) (fun l => read w a b x (i+l) j) := by
  have he : index b a j i = index a b i j := Nat.add_comm _ _
  have ht := run_read false L w hi hj le_rfl (slot_le false hi) x
  simpa only [child,read,he,slot,start,Bool.false_eq_true,ite_false] using ht

end Response.SATSign.SchurBits
