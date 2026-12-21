module

public import Response.Regular.SlotRank
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot Response.Regular.Mesh
open scoped Matrix
noncomputable section
namespace Response.Regular.Slot
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n d : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

def strip (f : X → Fin (n+1) → A × A) (p : X → ℝ) (H : A → A → ℝ) :=
  transition f p H - projector H

include g

theorem vanish (sym : ∀ a b, H a b = H b a) (hn : 0 < n) :
    strip f p H * projector H = 0 ∧ projector H * strip f p H = 0 := by
  simp only [strip,Matrix.sub_mul,Matrix.mul_sub,left_fixed g sym hn,right_fixed g sym hn,
    idempotent g,sub_self,and_self]

theorem path_factor (sym : ∀ a b, H a b = H b a) (l : Lone H o) (hn : 0 < n) (t : ℝ) :
    detPair (Mesh.path f p H o t) = (1+t) * (1-(t*n) • strip f p H).det := by
  rw [determinant g sym l hn t,← rank_one g t,← det_mul]
  congr 1
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,(vanish g sym hn).2,smul_zero,smul_zero,sub_zero]
  unfold strip
  push_cast
  module

end Response.Regular.Slot
