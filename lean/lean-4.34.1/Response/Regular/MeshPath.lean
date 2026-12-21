module

public import Response.Regular.MeshNorm
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot
open scoped Matrix
noncomputable section
namespace Response.Regular.Mesh
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n r : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

def detPair {J : Type} [Fintype J] [DecidableEq J] (M : Matrix (J ⊕ J) (J ⊕ J) ℝ) :=
  M.det

open scoped Classical

def path (f : X → Fin (n+1) → A × A) (p : X → ℝ) (H : A → A → ℝ) (o : A) :=
  Split.path (diagonal p) (minus f H) (plus f H o)

def RegularPath (f : X → Fin (n+1) → A × A) (p : X → ℝ) (H : A → A → ℝ) (o : A) :=
  ∀ t ∈ Set.Icc (0:ℝ) 1, detPair (path f p H o t) ≠ 0

namespace Chart

variable (B : Chart r f H)
include g

theorem determinant (inv : RegularPath f p H o) :
    (B.precision p o).PosDef ∧
      2^Fintype.card (Option (Dir H)) * (B.precision p o).det *
        (∏ i, weights H (n+1) i)^2 * (∏ x, p x) = detPair (path f p H o 1) := by
  unfold RegularPath path detPair at inv
  have e := Split.compute (I:=Fin r) (J:=Option (Dir H)) (K:=Option (Dir H))
    (P:=diagonal p) (B:=minus f H) (D:=diagonal (weights H (n+1))) B.E (posDef_diagonal_iff.mpr g.pos)
    (posDef_diagonal_iff.mpr (weight_pos H n)) (minus_eq B)
    (T:=plus f H o) inv
  rw [det_diagonal,det_diagonal] at e
  exact e

theorem stable_of_path (sym : ∀ a b, H a b = H b a) (l : Lone H o)
    (inv : RegularPath f p H o) : B.Stable p := by
  intro x hx
  have h := (B.determinant g inv).1.dotProduct_mulVec_pos hx
  rw [star_trivial] at h
  rw [B.action g sym l]
  linarith

end Chart
end Response.Regular.Mesh
