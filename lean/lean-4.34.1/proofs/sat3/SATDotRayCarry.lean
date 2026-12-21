module

public import SATDotRayPackBase
public import NorthBatch
@[expose] public section

/-! Packed differences. Only low digits are compared. Controls on all
lower digits prevent a carry or a borrow contaminating a readout. -/
namespace Response.SATSign.Middle.NorthFinite.RayMoment
open Pack Pack.Batch
set_option exponentiation.threshold 2000
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

def cap : ℕ := 2^850 - 1
def clean (x n : ℕ) : Bool := x &&& mask radix cap n == x

theorem clean_le {x n : ℕ} (h : clean x n = true) (j : ℕ) (hj : j < n) :
    digit radix x j ≤ cap :=
  lanes_bounded (w:=896) (t:=cap) (n:=n) (by decide +kernel)
    (by decide +kernel) (eq_of_beq h) hj

theorem digit_sum {x y j : ℕ} (h : ∀ d, d ≤ j →
    digit radix x d + digit radix y d < radix) :
    digit radix (x+y) j = digit radix x j + digit radix y j := by
  induction j generalizing x y with
  | zero =>
    have h₀ := h 0 le_rfl
    simp only [digit_lo] at h₀ ⊢
    rw [Nat.add_mod,Nat.mod_eq_of_lt h₀]
  | succ j ih =>
    have h₀ := h 0 (Nat.zero_le _)
    simp only [digit_lo] at h₀
    have he : x+y = (x%radix+y%radix) + radix*(x/radix+y/radix) := by
      rw [Nat.mul_add]
      have hx := Nat.mod_add_div x radix
      have hy := Nat.mod_add_div y radix
      omega
    have hd : (x+y) >>> 896 = (x >>> 896)+(y >>> 896) := by
      simp only [Nat.shiftRight_eq_div_pow,←show radix=2^896 from rfl]
      rw [he,Nat.add_mul_div_left _ _ radix_pos,Nat.div_eq_of_lt h₀,zero_add]
    rw [digit_hi,hd,digit_hi x,digit_hi y]
    exact ih (fun d hd' => by rw [←digit_hi,←digit_hi]; exact h _ (by omega))

theorem digit_three {x y z j : ℕ} (h : ∀ d, d ≤ j →
    digit radix x d + digit radix y d + digit radix z d < radix) :
    digit radix (x+y+z) j = digit radix x j + digit radix y j + digit radix z j := by
  have ht (d : ℕ) (hd : d ≤ j) : digit radix (x+y) d = digit radix x d + digit radix y d :=
    digit_sum (fun i hi => by have := h i (hi.trans hd); omega)
  rw [digit_sum (x:=x+y) (y:=z) (j:=j) (by
    intro d hd
    rw [ht d hd]
    exact h d hd),ht j le_rfl]

theorem congr_low {n x y : ℕ} (h : x % (1 <<< (896*n)) = y % (1 <<< (896*n)))
    (j : ℕ) (hj : j < n) : digit radix x j = digit radix y j := by
  have hd : radix^(j+1) ∣ (1 <<< (896*n)) := by
    rw [Nat.shiftLeft_eq,one_mul,pow_mul]
    exact pow_dvd_pow radix hj
  have hh := congrArg (fun z => z%radix^(j+1)) h
  rw [Nat.mod_mod_of_dvd _ hd,Nat.mod_mod_of_dvd _ hd,pow_succ] at hh
  exact (Nat.mod_mul_right_div_self x (radix^j) radix).symm.trans
    ((congrArg (fun z => z/radix^j) hh).trans (Nat.mod_mul_right_div_self y (radix^j) radix))

def ptest (a b c n : ℕ) : Bool :=
  let L := 1 <<< (896*n)
  clean a (n+1) && clean b (n+1) && clean c n &&
    decide ((c+(a>>>896)+b)%L=(a+(b>>>896))%L)

theorem ptest_ok {a b c n : ℕ} (h : ptest a b c n) (j : ℕ) (hj : j < n) :
    digit radix c j + digit radix a (j+1) + digit radix b j =
    digit radix a j + digit radix b (j+1) := by
  simp only [ptest,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨ha,hb⟩,hc⟩,he⟩
  have hh := congr_low he j hj
  have hl : ∀ d, d ≤ j → digit radix c d + digit radix (a>>>896) d + digit radix b d < radix :=
    fun d hd => by
      rw [←digit_hi]
      exact lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add
        (clean_le hc d (by omega)) (clean_le ha (d+1) (by omega)))
        (clean_le hb d (by omega))) (by decide +kernel)
  have hr : ∀ d, d ≤ j → digit radix a d + digit radix (b>>>896) d < radix :=
    fun d hd => by
      rw [←digit_hi]
      exact lt_of_le_of_lt (Nat.add_le_add (clean_le ha d (by omega))
        (clean_le hb (d+1) (by omega))) (by decide +kernel)
  rw [digit_three hl,digit_sum hr,←digit_hi,←digit_hi] at hh
  exact hh

#print axioms ptest_ok
end Response.SATSign.Middle.NorthFinite.RayMoment
