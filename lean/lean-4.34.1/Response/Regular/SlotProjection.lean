module

public import Response.Regular.SlotReplica
public import Response.Regular.SlotRankProduct
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot Response.Regular.Mesh
open scoped Matrix Kronecker
noncomputable section
namespace Response.Regular.Slot
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n d : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

variable {C : Type} [Fintype C] [DecidableEq C] {r : ℝ} (a : FixedInput C n r)

def limitRow (C : Type) [Fintype C] [DecidableEq C] (n : ℕ) (r : ℝ) :=
  projector (headTable (C:=C) r n)

omit [DecidableEq A] in
theorem normalized_column (H : A → A → ℝ) (total : (∑ a : A × A, H a.1 a.2 * live H a) = 1) :
    ∃ (U : Matrix (A × A) Unit ℝ) (V : Matrix Unit (A × A) ℝ),
      U*V = projector H ∧ V*U = 1 := by
  refine ⟨replicateCol Unit (live H),replicateRow Unit (Function.uncurry H),?_,?_⟩
  · ext a b
    simp [project_entry,Matrix.mul_apply,Function.uncurry]
  · ext i j
    simpa [Matrix.mul_apply,Function.uncurry,Matrix.one_apply] using total

include a
theorem tensor_limitRow :
    projector (Low.reference (C:=C) r) =
      (limitRow C n r ⊗ₖ limitRow C n r).submatrix (interchange C) (interchange C) := by
  ext u v
  rw [submatrix_apply,kroneckerMap_apply]
  simp only [limitRow,projector,of_apply,replica a,mul_eq_zero]
  split_ifs <;> first | ring1 | simp_all

end Response.Regular.Slot
