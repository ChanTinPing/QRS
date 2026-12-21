module

public import Response.ER.Affinity
public import Response.ER.ProbeLaw
@[expose] public section
open Finset Real
noncomputable section
namespace Response.ER.Channel
variable {I : Type} [Fintype I] {k : ℕ} (μ : Probe.Law I) (P : I → Letter k)

def mean : ℕ → (List (Letter k) → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => mean n (fun ps => Probe.avg μ (fun i => f (P i :: ps)))

theorem order (n : ℕ) {f g : List (Letter k) → ℝ} (h : ∀ ps, ps.length = n → f ps ≤ g ps) :
    mean μ P n f ≤ mean μ P n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    apply ih
    intro ps he
    exact Probe.mono μ fun _ => h _ (by simp [he])

theorem combine (n : ℕ) (x y : ℝ) (f g : List (Letter k) → ℝ) :
    mean μ P n (fun ps => x*f ps + y*g ps) = x*mean μ P n f + y*mean μ P n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [mean,Probe.add,Probe.scale]
    apply ih

def fpair (a b : Fin k) := Probe.avg μ (fun i => affinity (P i) a b)
def input (b : Fin k) := Probe.avg μ (fun i => error (P i) b)
variable (a b : Fin k)

theorem base_mean (n : ℕ) :
    mean μ P n (fun ps => base ps a b) = fpair μ P a b ^ n := by
  induction n with
  | zero => simp [mean,base,A,E]
  | succ n ih =>
    rw [mean]
    simp only [base_add,mul_comm _ (base _ _ _),Probe.scale]
    have he := combine μ P n (fpair μ P a b) 0 (fun ps => base ps a b) (fun _ => 0)
    simp only [zero_mul,add_zero,ih] at he
    rw [pow_succ]
    simp only [fpair,mul_comm (Probe.avg _ _) _] at he ⊢
    exact he

theorem cross_step (hab : b ≠ a) (n : ℕ) :
    mean μ P (n+1) (fun ps => cross ps a b) ≤
    fpair μ P a b * mean μ P n (fun ps => cross ps a b) +
    input μ P b * fpair μ P a b ^ n := by
  rw [← base_mean,← combine,mean]
  apply order
  intro ps _
  apply (Probe.mono μ (fun i => cross_add (P i) ps a b hab)).trans_eq
  simp only [Probe.add,mul_comm _ (cross _ _ _),mul_comm _ (base _ _ _),Probe.scale,
    fpair,input]
theorem fpair_nn : 0 ≤ fpair μ P a b := Probe.nonneg μ fun _ => sqrt_nonneg _
theorem input_nn : 0 ≤ input μ P b := Probe.nonneg μ fun _ => sqrt_nonneg _

theorem cross_mean (hab : b ≠ a) (n : ℕ) :
    mean μ P n (fun ps => cross ps a b) ≤
      n * input μ P b * fpair μ P a b ^ (n-1) := by
  induction n with
  | zero => simp [mean,cross,C,E]
  | succ n ih =>
    refine (cross_step μ P a b hab n).trans ?_
    apply (add_le_add (mul_le_mul_of_nonneg_left ih (fpair_nn μ P a b)) le_rfl).trans_eq
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]
      ring
end Response.ER.Channel
