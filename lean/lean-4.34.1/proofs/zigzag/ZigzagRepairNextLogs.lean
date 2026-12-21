module

public import ZigzagRepairNextRatio
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
@[expose] public section

/-! Elementary factorial and entropy inequalities. The estimates keep
their signs at zero, including the empty profile at exact identity. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

def Lfac (n : ℕ) := log (n.factorial:ℝ)
def mainTerm (n : ℕ) := (n:ℝ)*(log n - 1)

theorem Lfac_step (n : ℕ) :
    Lfac (n+1) = Lfac n + log ((n:ℝ)+1) := by
  unfold Lfac
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),add_comm]

theorem tangent {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x) :
    x*log a + x - a ≤ x*log x := by
  rcases hx.eq_or_lt with e|h
  · rw [← e]; linarith
  have f := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ha h)) h.le
  rw [log_div ha.ne' h.ne',mul_sub x (a/x),mul_div_cancel₀ _ h.ne'] at f
  linarith

theorem Lfac_lower (n : ℕ) : mainTerm n ≤ Lfac n := by
  induction n with
  | zero => simp [mainTerm,Lfac]
  | succ n ih =>
    rw [Lfac_step]
    unfold mainTerm at *
    rw [Nat.cast_succ]
    have h := tangent (a:=(n:ℝ)+1) (by positivity) (Nat.cast_nonneg n)
    linarith

theorem Lfac_upper (n : ℕ) : Lfac n ≤ mainTerm n + log n + 1 := by
  induction n with
  | zero => simp [mainTerm,Lfac]
  | succ n ih =>
    rw [Lfac_step]
    unfold mainTerm at *
    rw [Nat.cast_succ]
    by_cases h : n = 0
    · subst n; simp [Lfac]
    have q := tangent (a:=(n:ℝ)) (by positivity) (show 0 ≤ (n:ℝ)+1 by positivity)
    linarith

theorem Lfac_at (n : ℕ) {a : ℝ} (ha : 0 < a) :
    n*log a - a ≤ Lfac n := by
  refine le_trans ?_ (Lfac_lower n)
  unfold mainTerm
  linarith only [tangent ha (Nat.cast_nonneg n)]

theorem log_choose_at {k t : ℕ} (ht : t ≤ k) {a : ℝ} (ha : 0 < a) :
    log (k.choose t:ℝ) ≤ k * a - t * log a := by
  have q : (k.choose t:ℝ)*a^t ≤ (1+a)^k := by
    rw [add_comm,add_pow]
    refine le_trans ?_ (single_le_sum (f:= fun m => a^m*1^(k-m)*(k.choose m:ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le ht)))
    simp only [one_pow,mul_one,mul_comm,le_refl]
  have c : 0 < (k.choose t:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ht)
  have m := log_le_log (mul_pos c (pow_pos ha _)) q
  rw [log_mul c.ne' (by positivity),log_pow,log_pow] at m
  linarith only [m,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show 0 < 1+a by positivity))
    (Nat.cast_nonneg (α:=ℝ) k)]

#check convexOn_mul_log
#check Real.convexOn_mul_log
#check Real.log_two_gt_d9
#check Real.log_two_lt_d9
end Witness

end Response.Zigzag.Replica.FibreRepair
