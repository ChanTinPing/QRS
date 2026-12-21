module

public import Response.Regular.MeshSlotMap
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot
open scoped Matrix Classical
noncomputable section
namespace Response.Regular.Mesh
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n r : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

namespace Chart

variable (B : Chart r f H)

theorem lost (x : Fin r → ℝ) (i : Option (Dir H)) :
    ∑ a, (column f (edge H) i a:ℝ) * B.tangent x a = 0 := by
  rw [← B.right,tangent,cancel]
  rfl

theorem neutral (x : Fin r → ℝ) : ∑ a, B.tangent x a = 0 := by
  simpa [column] using B.lost x none

theorem symmetric (x : Fin r → ℝ) (i : Dir H) :
    project f (B.tangent x) (edge H i) = project f (B.tangent x) (edge H i).swap := by
  have t := B.lost x (some i)
  simp only [column,portDiff,Int.cast_sub,Int.cast_natCast,counts,sub_mul,sum_sub_distrib,
    sub_eq_zero] at t
  unfold project
  simp only [mul_comm (B.tangent x _),t]

theorem centre_act (x : Fin r → ℝ) (a : A × A) :
    ∑ w, Mesh.centred f H w a * B.tangent x w =
      ((n+1:ℕ):ℝ)*project f (B.tangent x) a := by
  simp only [Mesh.centred,project,sub_mul,sum_sub_distrib,← mul_sum,B.neutral,mul_zero,
    sub_zero,mul_div_cancel₀ _ (by positivity : ((n+1:ℕ):ℝ) ≠ 0)]
  exact sum_congr rfl fun w _ => mul_comm _ _

theorem act_none (o : A) (x : Fin r → ℝ) :
    (plus f H o *ᵥ B.tangent x) none =
      (√(((n+1:ℕ):ℝ)*H o o))⁻¹ * (((n+1:ℕ):ℝ)*project f (B.tangent x) (o,o)) := by
  simp only [plus,mulVec,dotProduct,of_apply,mul_assoc,← mul_sum,B.centre_act]

theorem act_some (o : A) (x : Fin r → ℝ) (i : Dir H) :
    (plus f H o *ᵥ B.tangent x) (some i) =
      unit H (n+1) i * (2 * ((n+1:ℕ):ℝ)*project f (B.tangent x) (edge H i)) := by
  simp only [plus,mulVec,dotProduct,of_apply,mul_assoc,← mul_sum,add_mul,sum_add_distrib,
    B.centre_act,← B.symmetric x i]
  ring

end Chart
end Response.Regular.Mesh
