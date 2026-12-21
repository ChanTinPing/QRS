module

public import Response.Regular.SlotRotate
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot Response.Regular.Mesh
open scoped Matrix
noncomputable section
namespace Response.Regular.Slot
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n d : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

def reversal (J : Type) [DecidableEq J] : Matrix (J ⊕ J) (J ⊕ J) ℝ :=
  fromBlocks (-1) 0 0 1

omit [Fintype X] in
theorem rev_left {J : Type} [Fintype J] [DecidableEq J]
    (M : Matrix (J ⊕ J) X ℝ) (i : J) (x : X) :
    (reversal J * M) (.inl i) x = -M (.inl i) x := by
  simp [Matrix.mul_apply,reversal,Fintype.sum_sum_type,Matrix.one_apply,ite_mul]

omit [Fintype X] in
theorem rev_right {J : Type} [Fintype J] [DecidableEq J]
    (M : Matrix (J ⊕ J) X ℝ) (i : J) (x : X) :
    (reversal J * M) (.inr i) x = M (.inr i) x := by
  simp [Matrix.mul_apply,reversal,Fintype.sum_sum_type,Matrix.one_apply,ite_mul]

omit [Fintype X] in
theorem signed {J : Type} [Fintype J] [DecidableEq J]
    (M : Matrix (Option J ⊕ Option J) X ℝ) (a b : X) :
    (Mᴴ * reversal (Option J) * M) a b =
      (M (.inr none) a * M (.inr none) b - M (.inl none) a * M (.inl none) b) +
      ∑ j : J, (M (.inr (some j)) a * M (.inr (some j)) b -
        M (.inl (some j)) a * M (.inl (some j)) b) := by
  rw [Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_option,Fintype.sum_option]
  simp only [Matrix.conjTranspose_apply,star_trivial,rev_left,rev_right,mul_neg,sum_neg_distrib,
    sum_sub_distrib]
  ring

end Response.Regular.Slot
