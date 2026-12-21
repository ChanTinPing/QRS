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

open scoped Classical

omit [Fintype X] in
theorem anchor_entry (H : A → A → ℝ) (i : Row H) (x : X) :
    anchor H X i x = mass H i := by
  rcases i with (_|_)|(_|_) <;> rfl

include g

theorem offset :
    anchor H X * diagonal p * (anchor H X)ᴴ = extra H := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,anchor_entry,Matrix.conjTranspose_apply,star_trivial,
    ← sum_mul,← mul_sum,g.norm,mul_one]
  rfl

theorem mean (a : A × A) : (∑ x, raw f H a x * p x) = 0 := by
  simp only [raw,of_apply,Mesh.centred,mul_sub,sum_sub_distrib,← sum_mul,g.norm,one_mul,
    mul_comm _ (p _),table_entry g.law,sub_self]

theorem cross :
    raw f H * diagonal p * (anchor H X)ᴴ = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,anchor_entry,Matrix.conjTranspose_apply,star_trivial,
    ← sum_mul,mean g,zero_mul,Matrix.zero_apply]

theorem mixed :
    anchor H X * diagonal p * (raw f H)ᴴ = 0 := by
  have t := congrArg Matrix.conjTranspose (cross g)
  have e : (diagonal p)ᴴ = diagonal p := by simp
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose,e,conjTranspose_zero,Matrix.mul_assoc] using t

theorem centered_gram (sym : ∀ a b, H a b = H b a) (o : A) :
    let U := Split.stack (minus f H) (plus f H o)
    U * diagonal p * Uᴴ =
      rotate (n+1) H o * (raw f H * diagonal p * (raw f H)ᴴ) * (rotate (n+1) H o)ᴴ +
        extra H := by
  intro U
  unfold U
  rw [actual _ sym,conjTranspose_add,conjTranspose_mul,Matrix.add_mul,Matrix.add_mul,
    Matrix.mul_add,Matrix.mul_add,offset g,← Matrix.mul_assoc (anchor H X * _) _ _,
    mixed g,Matrix.zero_mul,zero_add]
  simp only [Matrix.mul_assoc]
  have e := cross g
  rw [Matrix.mul_assoc] at e
  rw [e,Matrix.mul_zero,add_zero]

end Response.Regular.Slot
