module

public import Response.Regular.SlotCovariance
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot Response.Regular.Mesh
open scoped Matrix
noncomputable section
namespace Response.Regular.Slot
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n d : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

def transition (f : X → Fin (n+1) → A × A) (p : X → ℝ) (H : A → A → ℝ) :=
  of fun a b : A × A => pairs f p a.swap b / (((n+1:ℕ):ℝ)*H a.1 a.2*n)

def projector (H : A → A → ℝ) :=
  of fun a b : A × A => if H a.1 a.2 = 0 then (0:ℝ) else H b.1 b.2

open scoped Classical

include g

theorem extract (sym : ∀ a b, H a b = H b a) (hn : 0 < n) :
    flip (n+1) H * correction f p H =
      (n:ℝ) • transition f p H - ((n+1:ℕ):ℝ) • projector H := by
  ext a b
  rw [Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,
    sum_eq_single a.swap,flip,of_apply,ite_eq_left rfl,covariance g,Prod.fst_swap,
    Prod.snd_swap,sym a.2 a.1]
  · simp only [transition,projector,of_apply,smul_eq_mul]
    by_cases h : H a.1 a.2 = 0
    · simp [h]
    rw [ite_eq_right h]
    field_simp
  · intro j _ ne
    simp [flip,ne]
  · simp

theorem determinant (sym : ∀ a b, H a b = H b a) (l : Lone H o) (hn : 0 < n) (t : ℝ) :
    detPair (Mesh.path f p H o t) =
      (1 - t • ((n:ℝ) • transition f p H - ((n+1:ℕ):ℝ) • projector H)).det := by
  rw [signed_path g sym l,extract g sym hn]

end Response.Regular.Slot
