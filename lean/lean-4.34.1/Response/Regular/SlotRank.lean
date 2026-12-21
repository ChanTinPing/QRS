module

public import Response.Regular.SlotStationary
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot Response.Regular.Mesh
open scoped Matrix
noncomputable section
namespace Response.Regular.Slot
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n d : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

def live (H : A → A → ℝ) (a : A × A) : ℝ := if H a.1 a.2 = 0 then 0 else 1

omit [Fintype A] [DecidableEq A] in
theorem project_entry (H : A → A → ℝ) (a b : A × A) :
    projector H a b = live H a * H b.1 b.2 := by simp [projector,live,ite_mul]

include g
omit [DecidableEq A] in
theorem live_total : (∑ a : A × A, H a.1 a.2 * live H a) = 1 := by
  have e (a : A × A) : H a.1 a.2 * live H a = H a.1 a.2 := by
    by_cases h : H a.1 a.2 = 0 <;> simp [h,live]
  simp only [e]
  rw [Fintype.sum_prod_type]
  exact table_unit g.law (by positivity) g.norm

theorem idempotent : projector H * projector H = projector H := by
  ext i j
  rw [Matrix.mul_apply,project_entry]
  simp only [project_entry,mul_assoc,← mul_sum]
  simp only [← mul_assoc,← sum_mul,live_total g,one_mul]

theorem rank_one (t : ℝ) : (1 + t • projector H).det = 1 + t := by
  let u := fun a => t * live H a
  let v := Function.uncurry H
  have eq : t • projector H = replicateCol Unit u * replicateRow Unit v := by
    ext a b
    simp [project_entry,Matrix.mul_apply,u,v,Function.uncurry,mul_assoc]
  rw [eq,det_one_add_replicateCol_mul_replicateRow]
  simp only [u,v,Function.uncurry,dotProduct,mul_left_comm _ t,← mul_sum,live_total g,mul_one]

end Response.Regular.Slot
