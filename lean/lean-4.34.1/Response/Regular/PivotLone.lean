module

public import Response.Regular.PivotReference
public import Response.Regular.PivotSupport
@[expose] public section

open Finset Filter Topology Real
noncomputable section
namespace Response.Regular.Pivot

variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} {p : ℝ} (g : FixedInput C n p)
include g

theorem single_lone : Lone (headTable (C:=C) p n) none := by
  constructor
  · rw [head_formula g.equation g.norm,ite_eq_left (by trivial)]
    exact div_pos (mul_pos (g.letter _) (g.letter _)) g.qpos
  · intro a h
    cases a
    · contradiction
    rw [head_formula g.equation g.norm]
    simp [allowed]

theorem double_lone : Lone (Low.reference (C:=C) p) (none,none) := by
  have e (a : Labels C) : Low.reference p a a =
      headTable p n a.1 a.1 * headTable p n a.2 a.2 :=
    (planted_tensor g.equation g.norm (sub_pos.mpr (Low.limits g).2.1).ne' g.qpos.ne' a a).symm
  have h := single_lone g
  constructor
  · rw [e]
    exact mul_pos h.1 h.1
  · intro a ne
    rw [e]
    by_cases t : a.1 = none
    · rw [h.2 a.2 (fun r => ne (Prod.ext t r)),mul_zero]
    · rw [h.2 a.1 t,zero_mul]

end Response.Regular.Pivot
