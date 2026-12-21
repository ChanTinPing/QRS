module

public import Response.Regular.MeshSlotAct
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot
open scoped Matrix Classical
noncomputable section
namespace Response.Regular.Mesh
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n r : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

theorem squared {u d h : ℝ} (hd : 0 < d) (hh : 0 < h) :
    ((√(d*h))⁻¹ * (d*u)) ^ 2 = d * (u^2/h) := by
  rw [mul_pow,inv_pow,Real.sq_sqrt (by positivity)]
  field_simp

namespace Chart

variable (B : Chart r f H)
include g

theorem slot_norm (sym : ∀ a b, H a b = H b a) (l : Lone H o) (x : Fin r → ℝ) :
    (∑ i, (plus f H o *ᵥ B.tangent x) i ^ 2) =
      ((n+1:ℕ):ℝ) * ∑ a, project f (B.tangent x) a ^ 2 / H a.1 a.2 := by
  rw [oriented_sum g sym l _ (fun a h => by rw [h,div_zero]),Fintype.sum_option,
    mul_add,mul_sum,act_none,squared (by positivity) l.1]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  rw [act_some,unit,squared (by positivity) (edge_wt H i),← B.symmetric x i]
  simp only [Prod.fst_swap,Prod.snd_swap,sym (edge H i).2 (edge H i).1]
  ring

def precision (B : Chart r f H) (p : X → ℝ) (o : A) :=
  Split.kernel (diagonal p) (Split.left B.E) (plus f H o)

theorem action (sym : ∀ a b, H a b = H b a) (l : Lone H o) (x : Fin r → ℝ) :
    form f p H (B.tangent x) = -(x ⬝ᵥ B.precision p o *ᵥ x) / 2 := by
  rw [precision,Split.action _ _ p g.pos x,Split.apply_left]
  change form f p H (B.tangent x) = -((∑ i, B.tangent x i ^ 2 / p i) -
    ∑ j, (plus f H o *ᵥ B.tangent x) j ^ 2 / 2) / 2
  rw [← sum_div,B.slot_norm g sym l]
  have e (u v : ℝ) : u/(2*v) = u/v/2 := by ring
  simp only [form,e,← sum_div]
  ring

end Chart
end Response.Regular.Mesh
