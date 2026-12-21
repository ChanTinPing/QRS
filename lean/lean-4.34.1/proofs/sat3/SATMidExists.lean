module

public import SATMidMean
public import SATMidTotal
public import SATMidPacket
public import SATMidOperator
@[expose] public section

/-! The selected blind-end curvature is a genuine self-adjoint radial
operator, constructed without a full-support assumption on the prior. -/

noncomputable section
namespace Response.SATSign.Middle
open SAT
open SATModel.Boundary (rate)
open Finsupp
open scoped RealInnerProductSpace
local notation "P" => SATModel.Boundary.prior

theorem averaged_packet (e : Bool) (c : Place →₀ ℝ) :
    ‖linearCombination ℝ (averaged e) c‖ ≤ 1 * ‖linearCombination ℝ atom c‖ := by
  rw [one_mul]
  exact packet_norm atom_pos (averaged_symm e) (averaged_norm e) (averaged_bound e) c

def branchOp (e : Bool) : Space →L[ℝ] Space :=
  (linearCombination ℝ (averaged e)).extendOfNorm (linearCombination ℝ atom)

theorem branch_norm (e : Bool) : ‖branchOp e‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le atom_dense zero_le_one (averaged_packet e)

theorem branch_apply (e : Bool) (c : Place →₀ ℝ) :
    branchOp e (linearCombination ℝ atom c) = linearCombination ℝ (averaged e) c :=
  LinearMap.extendOfNorm_eq atom_dense ⟨1,averaged_packet e⟩ c

theorem branch_atom (e : Bool) (r : Place) : branchOp e (atom r) = averaged e r := by
  simpa only [linearCombination_single,one_smul] using branch_apply e (single r 1)

theorem branch_symm (e : Bool) : IsSelfAdjoint (branchOp e) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  apply atom_dense.induction_on x (p := fun x => ⟪branchOp e x,y⟫ = ⟪x,branchOp e y⟫)
    (isClosed_eq (by fun_prop) (by fun_prop))
  intro a
  let x := linearCombination ℝ atom a
  apply atom_dense.induction_on y (p := fun y => ⟪branchOp e x,y⟫ = ⟪x,branchOp e y⟫)
    (isClosed_eq (by fun_prop) (by fun_prop))
  intro b
  unfold x
  rw [branch_apply,branch_apply]
  simp only [linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right,averaged_symm]

def operator := branchOp true + branchOp false

theorem operator_norm : ‖operator‖ ≤ 2 :=
  (norm_add_le _ _).trans ((add_le_add (branch_norm true) (branch_norm false)).trans_eq
    (by norm_num))

theorem operator_symm : IsSelfAdjoint operator := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪branchOp true x + branchOp false x,y⟫ = ⟪x,branchOp true y + branchOp false y⟫
  rw [inner_add_left,inner_add_right]
  exact congrArg₂ (· + ·) ((branch_symm true).isSymmetric x y)
    ((branch_symm false).isSymmetric x y)

theorem operator_atom (r : Place) : operator (atom r) = averaged true r + averaged false r := by
  rw [operator,_root_.add_apply,branch_atom,branch_atom]

theorem operator_represents : Represents operator := by
  intro x p hx hp i
  let r : Place := (⟨x,hx⟩,⟨p,hp⟩)
  change operator (atom r) i = root i * image i r.1.val r.2.val
  rw [operator_atom,FunLike.coe_add,Pi.add_apply,averaged_coord,averaged_coord,image,mul_add]

theorem cost_identity {ν : ChannelLaw} (hcal : Calibrated P ν) :
    Reflection.costPair rate (End.blind P) ν =
      2 * rate ^ 2 * ⟪input hcal,operator (input hcal)⟫ :=
  operator_represents.cost hcal

end Response.SATSign.Middle
