module

public import Response.SATGraph.Completion
@[expose] public section

/-!
# Ordinary volume and the price of a marked order

There are K pairs and H holes on each side of the ordinary graph.
An increment of b pairs uses m=K-b shared requests. The exact
difference of log-volumes after paying for an ordered b-sublist
contains just two factorial differences, not three extensive terms.
-/

open scoped Classical
open Fintype Finset Real
noncomputable section
namespace Response.SATGraph

def lf (n : ℕ) := log (n.factorial : ℝ)
def logVolume (k h : ℕ) := 2 * lf (k+h) - 2 * lf h - lf k
def logMarks (k b : ℕ) := log (k.descFactorial b : ℝ)

private theorem log_factorial (n : ℕ) : (n.factorial:ℝ) ≠ 0 := by
  exact_mod_cast (Nat.factorial_pos n).ne'

theorem marks_eq (k b : ℕ) (hk : b ≤ k) : logMarks k b = lf k - lf (k-b) := by
  have he := congrArg (fun a : ℕ => log (a:ℝ)) (Nat.factorial_mul_descFactorial hk)
  have hm : (k.descFactorial b : ℝ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  simp only [Nat.cast_mul,log_mul (log_factorial _) hm] at he
  unfold logMarks lf
  linarith

theorem graph_entropy (I : Type) [Fintype I] [DecidableEq I] {k h : ℕ}
    (hk : Fintype.card I = k+h) :
    log (Fintype.card (OpenGraph I h) : ℝ) = logVolume k h := by
  have h₀ : h ≤ k+h := by omega
  have he := congrArg (fun a : ℕ => log (a:ℝ)) (Nat.choose_mul_factorial_mul_factorial h₀)
  have hp : ((k+h).choose h:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h₀).ne'
  have hd : ((k+h).descFactorial k:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : k ≤ k+h)).ne'
  simp only [Nat.cast_mul,Nat.add_sub_cancel,log_mul (mul_ne_zero hp (log_factorial _))
    (log_factorial _),log_mul hp (log_factorial _)] at he
  have hm := marks_eq (k+h) k (by omega)
  rw [show k+h-k=h by omega] at hm
  rw [graph_count,hk,Nat.add_sub_cancel,Nat.cast_mul,log_mul hp hd]
  unfold logMarks lf at hm
  unfold logVolume lf
  linarith

theorem factorial_diff (n b : ℕ) :
    lf (n+b) - lf n = ∑ i ∈ range b, log (((n+i+1:ℕ):ℝ)) := by
  have he (i : ℕ) : lf (n+(i+1)) - lf (n+i) = log ((n+i+1:ℕ):ℝ) := by
    rw [← Nat.add_assoc]
    unfold lf
    rw [Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (log_factorial _)]
    ring
  simpa only [he,Nat.add_zero] using (sum_range_sub (fun i => lf (n+i)) b).symm

theorem factorial_upper (n b : ℕ) :
    lf (n+b) - lf n ≤ b * log ((n+b:ℕ):ℝ) := by
  rw [factorial_diff]
  refine (sum_le_sum (g := fun _ => log ((n+b:ℕ):ℝ)) ?_).trans_eq ?_
  · intro i hi
    exact log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_left (mem_range.mp hi) n)
  · simp

theorem factorial_lower (n b : ℕ) :
    b * log ((n+1:ℕ):ℝ) ≤ lf (n+b) - lf n := by
  rw [factorial_diff]
  refine le_trans (b := ∑ _i ∈ range b, log ((n+1:ℕ):ℝ)) (by simp) ?_
  exact sum_le_sum fun i _ => log_le_log (by positivity) (by exact_mod_cast (by omega : n+1≤n+i+1))

def boundary (m b h : ℕ) : ℝ := 2*b*((h:ℝ)+2*b)/(m+1)

theorem volume_gap (m b h : ℕ) :
    logVolume (m+b+b) h - logVolume (m+b) h - logMarks (m+b) b ≤
      boundary m b h := by
  rw [marks_eq _ _ (by omega),Nat.add_sub_cancel]
  have h₁ := factorial_upper (m+b+h) b
  have h₂ := factorial_lower m (b+b)
  rw [← Nat.add_assoc,Nat.cast_add] at h₂
  have he : m+b+b+h = m+b+h+b := by omega
  unfold logVolume boundary
  rw [he]
  calc
    _ ≤ 2*b*(log ((m+b+h+b:ℕ):ℝ) - log ((m+1:ℕ):ℝ)) := by linarith
    _ ≤ 2*b*((((m+b+h+b:ℕ):ℝ) / ((m+1:ℕ):ℝ)) - 1) := by
      by_cases hb : b = 0
      · simp [hb]
      rw [← log_div (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) (by positivity)
    _ ≤ _ := by
      push_cast
      field_simp
      linarith

end Response.SATGraph
