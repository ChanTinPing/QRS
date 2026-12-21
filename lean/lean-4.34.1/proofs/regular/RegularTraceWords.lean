module

public import RegularLongPins
public import Response.Regular.SlotReplica
@[expose] public section

/-! Expanding the planted matrix trace as a cyclic word sum. -/
open Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit

namespace Marked

variable {A : Type} [Fintype A] [DecidableEq A] (T : Matrix A A ℝ)

private theorem paths (n : ℕ) (a b : A) :
    (T^(n+1)) a b =
      ∑ z : Fin n → A, ∏ i : Fin (n+1), T (Fin.cons (α := fun _ => A) a z i) (Fin.snoc (α := fun _ => A) z b i) := by
  induction n generalizing a with
  | zero =>
    rw [Fintype.sum_unique,Fin.prod_univ_one,Fin.cons_zero]
    conv_lhs => rw [Nat.zero_add,pow_one]
    congr 1
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A)),
      Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    rw [ih,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    change _ = ∏ i : Fin (n+2), T (Fin.cons (α := fun _ => A) a (Fin.cons (α := fun _ => A) c z) i) (Fin.snoc (α := fun _ => A) (Fin.cons (α := fun _ => A) c z) b i)
    conv_rhs => rw [← Fin.cons_snoc_eq_snoc_cons,Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]

theorem trace_words (n : ℕ) :
    Matrix.trace (T^(n+1)) = ∑ z : Fin (n+1) → A, ∏ i, T (z i) (z (i+1)) := by
  rw [Matrix.trace,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A)),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply,paths]
  refine sum_congr rfl fun z _ => prod_congr rfl fun i _ => ?_
  change T (Fin.cons (α := fun _ => A) a z i) (Fin.snoc (α := fun _ => A) z a i) = T (Fin.cons (α := fun _ => A) a z i) (Fin.cons (α := fun _ => A) a z (i+1))
  congr 1
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last,Fin.last_add_one,Fin.cons_zero]
  · rw [Fin.snoc_castSucc,Fin.coeSucc_eq_succ,Fin.cons_succ]

/-- Sum over the outgoing label at each vertex. Conditioning on the
word fixes that label, leaving precisely one cyclic product. -/
theorem trace_kernel {W : Type} [Fintype W] (n : ℕ) (p : W → ℝ)
    (out : Fin (n+1) → W → A) (cost : Fin (n+1) → A → W → ℝ)
    (entry : ∀ i u v, T u v = ∑ w, p w * (if out i w = v then cost i u w else 0)) :
    Matrix.trace (T^(n+1)) =
      ∑ y : Fin (n+1) → W, (∏ i, p (y i)) *
        ∏ i, cost i (out (i-1) (y (i-1))) (y i) := by
  have term (z : Fin (n+1) → A) :
      ∏ i, T (z i) (z (i+1)) =
        ∑ y : Fin (n+1) → W, ∏ i,
          p (y i) * (if out i (y i) = z i then cost i (z (i-1)) (y i) else 0) := by
    refine Eq.trans ?_ (Fintype.prod_sum (κ := fun _ : Fin (n+1) => W)
      (fun i w => p w * (if out i w = z i then cost i (z (i-1)) w else 0)))
    refine Fintype.prod_equiv (Equiv.addRight (1 : Fin (n+1))) _ _ fun i => ?_
    change T (z i) (z (i+1)) = ∑ w, p w *
      (if out (i+1) w = z (i+1) then cost (i+1) (z (i+1-1)) w else 0)
    rw [add_sub_cancel_right,entry (i+1)]
  rw [trace_words]
  simp_rw [term]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single (fun i => out i (y i))]
  · simp [prod_mul_distrib]
  · intro z _ h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (by simp [Ne.symm hi])
  · exact fun h => (h (mem_univ _)).elim

#print axioms trace_kernel
#print axioms trace_words
end Marked
end Response.Regular.PairingLimit
