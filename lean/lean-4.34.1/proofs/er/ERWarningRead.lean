module

public import ERWarningLaw
@[expose] public section

/-! The exact cavity output of a free, symmetric input list. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {k n : ℕ} (hk : 2 ≤ k)

theorem eval_permute (e : Equiv.Perm (Fin k)) (us : List ℝ) (f : State k → ℝ) :
    eval us (fun M => f (M.map e.toEmbedding)) = eval us f := by
  induction us generalizing f with
  | nil => simp [eval]
  | cons u us ih =>
    have step' (M : State k) :
        ER.step u (fun T => f (T.map e.toEmbedding)) M = ER.step u f (M.map e.toEmbedding) := by
      unfold ER.step
      rw [← Equiv.sum_comp e (fun a => f ((M.map e.toEmbedding).erase a))]
      simp only [map_erase]
      rfl
    rw [eval,funext step',ih,eval]

theorem hard_uniform (us : List ℝ) (a b : Fin k) :
    eval us (readLetter (some a)) = eval us (readLetter (some b)) := by
  let e := Equiv.swap a b
  have eq (M : State k) :
      readLetter (some (e a)) (M.map e.toEmbedding) = readLetter (some a) M := by
    have h : M.map e.toEmbedding = {e a} ↔ M = {a} := by
      rw [← show ({a}:State k).map e.toEmbedding = {e a} by simp]
      exact (map_injective e.toEmbedding).eq_iff
    simp [readLetter,exactOne,h]
  have pay := eval_permute e us (readLetter (some (e a)))
  simp_rw [eq] at pay
  rwa [show e a = b by simp [e]] at pay

theorem read_cavity (u : Inputs n) (x : Option (Fin k)) :
    avg (product hk u) (fun w => readLetter x (physicalMissing w)) =
      ER.Z k (inputs u) * (theta hk (message hk u)).w x := by
  rw [product_eval]
  have hp := z_pos hk u
  cases x with
  | none =>
    rw [theta_blank]
    exact (mul_div_cancel₀ _ hp.ne').symm
  | some a =>
    have h := sum_eval hk (inputs u) univ (@readLetter k)
    simp_rw [read_letter_sum] at h
    rw [Fintype.sum_option] at h
    have eq (b : Fin k) : eval (inputs u) (readLetter (some b)) =
        eval (inputs u) (readLetter (some a)) := hard_uniform _ b a
    have z : (∑ b : Fin k, eval (inputs u) (readLetter (some b))) =
        k * eval (inputs u) (readLetter (some a)) := by
      rw [sum_congr rfl (fun b _ => eq b),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [z] at h
    change ER.Z k (inputs u) =
      Y k (inputs u) + k * eval (inputs u) (readLetter (some a)) at h
    change _ = ER.Z k (inputs u) * ((1 - Y k (inputs u)/ER.Z k (inputs u))/k)
    have pk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    rw [← mul_div_assoc,mul_sub,mul_one,mul_div_cancel₀ _ hp.ne',eq_div_iff pk.ne']
    linarith only [h]

#print axioms read_cavity
end Response.ERLower.WordKernel
