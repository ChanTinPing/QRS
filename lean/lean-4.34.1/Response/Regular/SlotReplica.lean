module

public import Response.Regular.SlotJoint
public import Mathlib.LinearAlgebra.Matrix.Kronecker
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot Response.Regular.Mesh
open scoped Matrix Kronecker
noncomputable section
namespace Response.Regular.Slot
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n d : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

variable {C : Type} [Fintype C] [DecidableEq C] {r : ℝ} (a : FixedInput C n r)

def step (C : Type) [Fintype C] [DecidableEq C] (n : ℕ) (r : ℝ) :=
  transition (singlePort (C:=C) (n:=n)) (fun x => starLaw r x.val) (headTable r n)

theorem entry (r : ℝ) (u v : Labels C) (i j : Fin (n+1)) (h : i ≠ j) :
    step C n r u v = two singlePort (fun x => starLaw r x.val) u.swap v i j /
      headTable r n u.1 u.2 := by
  have hn : 0 < n := by omega
  rw [step,transition,of_apply,single_pairs r _ _ i j h]
  rw [show ((n+1:ℕ):ℝ)*headTable r n u.1 u.2*n = (((n+1:ℕ):ℝ)*n)*headTable r n u.1 u.2 by ring]
  exact mul_div_mul_left _ _ (by positivity)

include a

theorem replica (u : Labels C × Labels C) :
    Low.reference r u.1 u.2 =
      headTable r n (interchange C u).1.1 (interchange C u).1.2 *
      headTable r n (interchange C u).2.1 (interchange C u).2.2 :=
  (planted_tensor a.equation a.norm (sub_pos.mpr (Low.limits a).2.1).ne' a.qpos.ne' u.1 u.2).symm

theorem tensor_step (hn : 0 < n) :
    transition (wordPorts (d:=n) (C:=C)) (pairedLaw r) (Low.reference r) =
      (step C n r ⊗ₖ step C n r).submatrix (interchange C) (interchange C) := by
  let i : Fin (n+1) := ⟨0,by omega⟩
  let j : Fin (n+1) := ⟨1,by omega⟩
  have h : i ≠ j := by simp [i,j]
  ext u v
  rw [submatrix_apply,kroneckerMap_apply,entry _ _ _ i j h,entry _ _ _ i j h,
    transition,of_apply,joint r _ _ i j h,replica a u]
  conv_lhs => rhs; rw [mul_right_comm]
  rw [mul_div_mul_left _ _ (by positivity : ((n+1:ℕ):ℝ)*n ≠ 0),div_mul_div_comm]
  rfl

end Response.Regular.Slot
