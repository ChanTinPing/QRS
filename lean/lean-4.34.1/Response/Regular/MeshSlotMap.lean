module

public import Response.Regular.MeshOrient
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot
open scoped Matrix Classical
noncomputable section
namespace Response.Regular.Mesh
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n r : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

def unit (H : A → A → ℝ) (d : ℕ) (i : Dir H) :=
  (√(2*d*H (edge H i).1 (edge H i).2))⁻¹

def weights (H : A → A → ℝ) (d : ℕ) : Option (Dir H) → ℝ
  | none => 1
  | some i => unit H d i

def minus (f : X → Fin (n+1) → A × A) (H : A → A → ℝ) : Matrix (Option (Dir H)) X ℝ :=
  of fun i x => weights H (n+1) i * (column f (edge H) i x:ℝ)

def centred (f : X → Fin (n+1) → A × A) (H : A → A → ℝ) (x : X) (a : A × A) :=
  siteCount f a.1 a.2 x - ((n+1:ℕ):ℝ)*H a.1 a.2

def plus (f : X → Fin (n+1) → A × A) (H : A → A → ℝ) (o : A) :
    Matrix (Option (Dir H)) X ℝ :=
  of fun i x => match i with
  | none => (√(((n+1:ℕ):ℝ)*H o o))⁻¹ * centred f H x (o,o)
  | some j => unit H (n+1) j * (centred f H x (edge H j) + centred f H x (edge H j).swap)

theorem weight_pos (H : A → A → ℝ) (n : ℕ) (i : Option (Dir H)) :
    0 < weights H (n+1) i := by
  cases i with
  | none => exact zero_lt_one
  | some j => have := edge_wt H j; unfold weights unit; positivity

theorem minus_eq (B : Chart r f H) :
    minus f H = diagonal (weights H (n+1)) * Split.bottom B.E := by
  ext i x
  simp only [diagonal_mul,minus,of_apply,Split.bottom,Split.liftMat,submatrix_apply,
    Matrix.map_apply,LinearMap.toMatrix'_apply,LinearEquiv.coe_coe,B.law,id_eq,on_atom]
  rfl

end Response.Regular.Mesh
