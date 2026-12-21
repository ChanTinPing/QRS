module

public import Response.Regular.SlotMetric
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot Response.Regular.Mesh
open scoped Matrix
noncomputable section
namespace Response.Regular.Slot
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n d : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

set_option synthInstance.maxSize 4096

theorem self_rotate (H : A → A → ℝ) (o : A) (d : ℕ) (i : Dir H) :
    rotate d H o (.inl (some i)) (o,o) = 0 ∧
    rotate d H o (.inr (some i)) (o,o) = 0 ∧
    rotate d H o (.inr none) (edge H i) = 0 ∧
    rotate d H o (.inr none) (edge H i).swap = 0 := by
  obtain ⟨a,b⟩ := diagonal_ne H o i
  simp [rotate,a,b,Ne.symm a,Ne.symm b]

theorem complete (sym : ∀ a b, H a b = H b a) (l : Lone H o) (n : ℕ) :
    rotate (n+1) H o * baseline (n+1) H * (rotate (n+1) H o)ᴴ + extra H = 1 := by
  ext i j
  rw [Matrix.add_apply,Matrix.mul_assoc,apply_rotate,Matrix.one_apply]
  have z (x : A × A) : rotate (n+1) H o (.inl none) x = 0 := rfl
  have t : rotate (n+1) H o (.inr none) (o,o) = (√(((n+1:ℕ):ℝ)*H o o))⁻¹ := by
    simp [rotate]
  have pa (i : Dir H) := rotate_cases H o (n+1) i
  have pb (i : Dir H) := self_rotate H o (n+1) i
  have hs (i : Dir H) := sym (edge H i).2 (edge H i).1
  have e (i : Dir H) : unit H (n+1) i *
      (((n+1:ℕ):ℝ)*H (edge H i).1 (edge H i).2 * unit H (n+1) i +
        ((n+1:ℕ):ℝ)*H (edge H i).1 (edge H i).2 * unit H (n+1) i) = 1 :=
    double_sq (by positivity) (edge_wt H i)
  rcases i with (_|i)|(_|i) <;> rcases j with (_|j)|(_|j) <;>
    simp only [baseline,diagonal_mul,Matrix.conjTranspose_apply,star_trivial,extra,of_apply,
      mass,z,t,pa,pb,Prod.fst_swap,Prod.snd_swap,hs] <;> simp
  all_goals try exact single_sq (mul_pos (by positivity) l.1)
  all_goals by_cases h : i = j <;> simp [h,sub_eq_add_neg]
  all_goals simpa using e j

end Response.Regular.Slot
