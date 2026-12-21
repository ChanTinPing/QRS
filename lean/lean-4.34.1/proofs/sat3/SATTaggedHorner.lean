module

public import Response.SATSign.FaceHighOuter
@[expose] public section

/-! All three frozen columns have nonnegative coefficients. Keep them
unsigned through the whole Horner sweep; ceiling is used on C only. -/
namespace Response.SATSign.Tagged.Packing

def divup (m d : Nat) : Nat := (m + (d-1))/d

def rd (up : Bool) (d z v : Nat) : Nat :=
  if up then divup (z*v) d else z*v/d

def run (up : Bool) (d z : Nat) : List Nat → Nat
  | [] => 0
  | v::L => v + rd up d z (run up d z L)

def col (up : Bool) (N : Nat) (L : List Nat) (k : Nat) :=
  rd up (N*N) (k*k) (run up (N*N) (N*N-k*k) (0::L))

theorem rd_le {d z : Nat} (hd : 0 < d) (hz : z ≤ d) (up : Bool) (v : Nat) :
    rd up d z v ≤ v := by
  have hh := Nat.mul_le_mul_right v hz
  rw [Nat.mul_comm d v] at hh
  cases up
  · change z*v/d ≤ v
    rw [Nat.div_le_iff_le_mul hd]
    omega
  · change (z*v+(d-1))/d ≤ v
    rw [Nat.div_le_iff_le_mul hd]
    omega

theorem run_le {d z : Nat} (hd : 0 < d) (hz : z ≤ d) (up : Bool) (L : List Nat) :
    run up d z L ≤ L.sum := by
  induction L with
  | nil => exact le_rfl
  | cons v L ih =>
    rw [run,List.sum_cons]
    exact Nat.add_le_add_left ((rd_le hd hz up _).trans ih) _

theorem col_le {N k : Nat} (hN : 0 < N) (hk : k ≤ N) (up : Bool) (L : List Nat) :
    col up N L k ≤ L.sum := by
  have hd := Nat.mul_pos hN hN
  exact (rd_le hd (Nat.mul_le_mul hk hk) up _).trans (by
    simpa using run_le hd (Nat.sub_le (N*N) (k*k)) up (0::L))

theorem rd_lo {d : Nat} (hd : 0 < d) (z v : Nat) :
    (rd false d z v : ℝ) ≤ (z:ℝ)/d * v := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have hm : rd false d z v * d ≤ z*v := Nat.div_mul_le_self (z*v) d
  exact_mod_cast hm

theorem rd_hi {d : Nat} (hd : 0 < d) (z v : Nat) :
    (z:ℝ)/d * v ≤ (rd true d z v : ℝ) := by
  have h : z*v + (d-1) < ((z*v + (d-1))/d+1)*d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  rw [Nat.succ_mul] at h
  have hb : z*v ≤ rd true d z v * d := by
    change z*v ≤ ((z*v+(d-1))/d)*d
    omega
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact_mod_cast hb

noncomputable def evalAt (z : ℝ) : List Nat → ℝ
  | [] => 0
  | v::L => v + z * evalAt z L

theorem run_lo {d : Nat} (hd : 0 < d) (z : Nat) (L : List Nat) :
    (run false d z L : ℝ) ≤ evalAt ((z:ℝ)/d) L := by
  induction L with
  | nil => simp [run,evalAt]
  | cons v L ih =>
    rw [run,Nat.cast_add, evalAt]
    exact add_le_add (le_refl _) ((rd_lo hd z _).trans
      (mul_le_mul_of_nonneg_left ih (by positivity)))

theorem run_hi {d : Nat} (hd : 0 < d) (z : Nat) (L : List Nat) :
    evalAt ((z:ℝ)/d) L ≤ (run true d z L : ℝ) := by
  induction L with
  | nil => simp [run,evalAt]
  | cons v L ih =>
    rw [run,Nat.cast_add, evalAt]
    exact add_le_add (le_refl _) ((mul_le_mul_of_nonneg_left ih
      (by positivity)).trans (rd_hi hd z _))

theorem grid_sq {N k : Nat} (hN : 0 < N) (hk : k ≤ N) :
    ((k*k:Nat):ℝ)/((N*N:Nat):ℝ) = ((k:ℝ)/N)^2 ∧
    ((N*N-k*k:Nat):ℝ)/((N*N:Nat):ℝ) = 1-((k:ℝ)/N)^2 := by
  rw [Nat.cast_sub (Nat.mul_le_mul hk hk),sub_div,div_self (by positivity)]
  rw [div_pow]
  simp [Nat.cast_mul, sq]

theorem col_lo {N k : Nat} (hN : 0 < N) (hk : k ≤ N) (L : List Nat) :
    (col false N L k : ℝ) ≤ ((k:ℝ)/N)^2*evalAt (1-((k:ℝ)/N)^2) (0::L) := by
  have hd := Nat.mul_pos hN hN
  rw [← (grid_sq hN hk).2, ← (grid_sq hN hk).1]
  exact (rd_lo hd _ _).trans
    (mul_le_mul_of_nonneg_left (run_lo hd _ _) (by positivity))

theorem col_hi {N k : Nat} (hN : 0 < N) (hk : k ≤ N) (L : List Nat) :
    ((k:ℝ)/N)^2*evalAt (1-((k:ℝ)/N)^2) (0::L) ≤ (col true N L k : ℝ) := by
  have hd := Nat.mul_pos hN hN
  rw [← (grid_sq hN hk).2, ← (grid_sq hN hk).1]
  exact (mul_le_mul_of_nonneg_left (run_hi hd _ _) (by positivity)).trans
    (rd_hi hd _ _)

#print axioms col_lo
#print axioms col_hi
end Response.SATSign.Tagged.Packing
