module

public import Response.Regular.MeshPath
public import Response.Regular.MeshPrice
public import Response.Regular.MeshGaussian
@[expose] public section

open MeasureTheory Real Finset Matrix Response.Regular.Pivot
open scoped Matrix Classical
noncomputable section
namespace Response.Regular.Mesh
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n r : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

theorem scale_identity {u v w d a b t m : ℝ} (hd : 0 < d)
    (det : a*d*b*t = m) (price : u^2*v^2*t = w) (norm : a*b*w = 2) :
    (u*(√d)⁻¹*v)^2 * m = 2 := by
  rw [← det,mul_pow,mul_pow,inv_pow,sq_sqrt hd.le]
  calc
    _ = a*b*(u^2*v^2*t) := by field_simp
    _ = 2 := by rw [price,norm]

namespace Chart

variable (B : Chart r f H)
include g

theorem integral (sym : ∀ a b, H a b = H b a) (l : Lone H o)
    (inv : RegularPath f p H o) :
    (∫ x, exp (form f p H (B.tangent x))) =
      (√(B.precision p o).det)⁻¹ * √(2*π)^r := by
  simp only [B.action g sym l,gaussian (B.determinant g inv).1,Fintype.card_fin]

theorem mass (sym : ∀ a b, H a b = H b a) (l : Lone H o)
    (inv : RegularPath f p H o) :
    prefactor (n+1) p H * (∫ x, exp (form f p H (B.tangent x))) =
      √(2 / detPair (path f p H o 1)) := by
  obtain ⟨stable,det⟩ := B.determinant g inv
  have hd := stable.det_pos
  have eq := scale_identity hd det (Mesh.normalized n H g.pos B.dimension) (normalize_weights H n)
  rw [B.integral g sym l inv,← mul_assoc,← (eq_div_iff (inv 1 ⟨zero_le_one,le_rfl⟩)).mpr eq,
    Real.sqrt_sq (by have := prefactor_pos n H g.pos; positivity)]

end Chart
end Response.Regular.Mesh
