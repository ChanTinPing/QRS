module

public import Response.Regular.PivotEdges
@[expose] public section

open Finset Filter Topology Real
noncomputable section
namespace Response.Regular.Pivot

variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} {p : ℝ} (g : FixedInput C n p)

include g

theorem live_head (a b : Option C) (h : headTable p n a b ≠ 0) : allowed a b := by
  by_contra v
  rw [head_formula g.equation g.norm,ite_eq_right v] at h
  exact h rfl

theorem integral_single (size : 3 ≤ Fintype.card C) (room : 2*Fintype.card C ≤ n) :
    Integral (fun x : GoodWord C (n+1) => portPair x.val) (edge (headTable p n)) :=
  single size room _ (fun i => live_head g _ _ (edge_wt _ i).ne') (edge_inj _) (edge_ne _)

theorem live_pair (a b : Labels C) (h : Low.reference p a b ≠ 0) : compatible a b := by
  unfold Low.reference productTable at h
  rw [← planted_tensor g.equation g.norm (sub_pos.mpr (Low.limits g).2.1).ne' g.qpos.ne'] at h
  exact ⟨live_head g _ _ (left_ne_zero_of_mul h),live_head g _ _ (right_ne_zero_of_mul h)⟩

theorem integral_double (size : 3 ≤ Fintype.card C) (room : 2*Fintype.card C ≤ n) :
    Integral (wordPorts (C:=C) (d:=n)) (edge (Low.reference p)) :=
  double size room _ (fun i => live_pair g _ _ (edge_wt _ i).ne') (edge_inj _) (edge_ne _)

end Response.Regular.Pivot
