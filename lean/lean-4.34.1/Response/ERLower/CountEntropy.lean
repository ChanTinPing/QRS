module

public import Response.ERLower.PairingStabilizer
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section

/-! Finite entropy estimates for likelihoods on fixed physical inventories. -/
open Real Finset Fintype
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower.PairingOrbit

def xlog (n : ℕ) : ℝ := n * log n
def logFact (n : ℕ) : ℝ := log n.factorial
def errFact (n : ℕ) : ℝ := logFact n - xlog n + n

theorem log_nat_succ (n : ℕ) :
    logFact (n+1) = logFact n + log ((n:ℝ)+1) := by
  unfold logFact
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    log_mul (by positivity) (by positivity), add_comm]

theorem log_step {n : ℕ} (hn : n ≠ 0) :
    1/((n:ℝ)+1) ≤ log ((n:ℝ)+1) - log n ∧
    (n:ℝ) * (log ((n:ℝ)+1) - log n) ≤ 1 := by
  have hp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h1 : 0 < (n:ℝ)+1 := by positivity
  have h := show log ((n:ℝ)+1) - log n = log (((n:ℝ)+1)/n) by
    rw [log_div h1.ne' hp.ne']
  have e : 1 - (((n:ℝ)+1)/n)⁻¹ = 1/((n:ℝ)+1) := by field_simp; ring
  have f : (((n:ℝ)+1)/n-1) * (n:ℝ) = 1 := by field_simp; ring
  rw [h]
  refine ⟨by simpa only [e] using one_sub_inv_le_log_of_pos (div_pos h1 hp),?_⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos h1 hp)) hp.le).trans_eq f

theorem xlog_step (n : ℕ) :
    xlog (n+1) - xlog n ≤ 1 + log ((n:ℝ)+1) := by
  by_cases he : n = 0
  · subst n; simp [xlog]
  have h := (log_step he).2
  unfold xlog
  push_cast
  linarith

theorem xlog_mono : Monotone xlog := by
  intro a b hab
  by_cases ha : a = 0
  · subst a
    have hn : (0:ℝ) ≤ b := by positivity
    by_cases hb : b = 0
    · simp [hb]
    have hp : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    simp only [xlog, Nat.cast_zero, zero_mul]
    exact mul_nonneg hn (log_nonneg hp)
  · have ha' : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
    exact mul_le_mul hab' (log_le_log (zero_lt_one.trans_le ha') hab') (log_nonneg ha') (by positivity)

theorem xlog_inc_bound {a b : ℕ} (hab : a ≤ b) :
    xlog b - xlog a ≤ (b-a : ℕ) * (1 + log ((b:ℝ)+1)) := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hab
  simp only [Nat.add_sub_cancel_left]
  induction c with
  | zero => simp
  | succ c ih =>
    have h : log ((a+c:ℕ)+1:ℝ) ≤ log ((a+(c+1):ℕ)+1:ℝ) := by
      apply log_le_log (by positivity)
      push_cast
      linarith
    have h' := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ c by positivity)
    have hc := xlog_step (a+c)
    have ha : a+c+1 = a+(c+1) := Nat.add_assoc _ _ _
    simp only [ha] at hc
    have i := ih (Nat.le_add_right a c)
    push_cast at h h' hc i ⊢
    linarith

theorem errFact_nonneg (n : ℕ) : 0 ≤ errFact n := by
  induction n with
  | zero => simp [errFact,logFact,xlog]
  | succ n ih =>
    rw [errFact,log_nat_succ]
    have h := xlog_step n
    unfold errFact at ih
    push_cast
    linarith

theorem errFact_le (n : ℕ) : errFact n ≤ 1 + log n := by
  induction n with
  | zero => simp [errFact,logFact,xlog]
  | succ n ih =>
    by_cases he : n=0
    · subst n; simp [errFact,logFact,xlog]
    have h := (log_step he).1
    have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ (n:ℝ)+1 by positivity)
    have h'' : 1/((n:ℝ)+1) * ((n:ℝ)+1) = 1 := by field_simp
    rw [h''] at h'
    have id : errFact (n+1) - errFact n =
        1-(n:ℝ)*(log ((n:ℝ)+1)-log n) := by
      unfold errFact xlog
      rw [log_nat_succ]
      push_cast
      ring
    push_cast
    nlinarith

theorem errFact_bounded {n N : ℕ} (h : n ≤ N) :
    0 ≤ errFact n ∧ errFact n ≤ 1+log ((N:ℝ)+1) := by
  refine ⟨errFact_nonneg n,(errFact_le n).trans ?_⟩
  apply add_le_add_right
  by_cases he : n=0
  · rw [he,Nat.cast_zero,log_zero]
    exact log_nonneg (by linarith [show (0:ℝ) ≤ N by positivity])
  · have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero he
    apply log_le_log hn
    have h' : (n:ℝ) ≤ N := by exact_mod_cast h
    linarith

variable {A : Type*} [Fintype A]

def countEntropy (z : A → ℕ) : ℝ := xlog (∑ a, z a) - ∑ a, xlog (z a)

theorem countEntropy_nonneg (z : A → ℕ) : 0 ≤ countEntropy z := by
  unfold countEntropy xlog
  rw [sub_nonneg, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  by_cases h : z a = 0
  · simp [h]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h)
  have hh : z a ≤ ∑ b, z b := Finset.single_le_sum (f:=z) (fun _ _ => Nat.zero_le _) (mem_univ a)
  exact_mod_cast hh

theorem entropy_remove_bound (z r : A → ℕ) (hr : ∀ a, r a ≤ z a) :
    countEntropy z-countEntropy r ≤
      ((∑ a,z a)-(∑ a,r a):ℕ)*(1+log ((↑(∑ a,z a):ℝ)+1)) := by
  have hs : ∑ a, r a ≤ ∑ a, z a := Finset.sum_le_sum (fun a _ => hr a)
  have hh := xlog_inc_bound hs
  have hd : ∑ a,xlog (r a) ≤ ∑ a,xlog (z a) :=
    Finset.sum_le_sum (fun a _ => xlog_mono (hr a))
  unfold countEntropy
  linarith

end Response.ERLower.PairingOrbit

#print axioms Response.ERLower.PairingOrbit.errFact_bounded
#print axioms Response.ERLower.PairingOrbit.entropy_remove_bound
