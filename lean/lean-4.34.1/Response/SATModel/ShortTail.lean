module

public import Response.SATModel.Basis
@[expose] public section

/-!
# Only the first 62 coefficients of a probe are needed

Though the reproducible table generator uses 132 coefficients to
compute the small Gram matrix, its three rounded outputs can be
checked against only 62 coefficients with room to spare.
-/
noncomputable section
namespace Response.SATModel.Field
open Real Finset
open scoped RealInnerProductSpace

def SmallProbe (p : Probe) : Prop := 1-p.val.val ≤ 0.78
def p31 := point 0.31 (by norm_num) (by norm_num)
def p78 := point 0.78 (by norm_num) (by norm_num)

theorem small31 : SmallProbe p31 := by norm_num [SmallProbe,p31,point]
theorem small78 : SmallProbe p78 := by norm_num [SmallProbe,p78,point]

variable {p : Probe}

theorem SmallProbe.norm (hp : SmallProbe p) : ‖atom p‖ ≤ 1 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [one_pow,←real_inner_self_eq_norm_sq,atom_inner,hitCost,←log_inv]
  have hu := sub_nonneg.mpr p.val.property.2
  have hd : 0.3916 ≤ 1-(1-p.val.val)*(1-p.val.val) := by
    linarith only [mul_self_le_mul_self hu hp]
  have hd' := lt_of_lt_of_le (by norm_num : (0:ℝ)<0.3916) hd
  apply (log_le_iff_le_exp (inv_pos.mpr hd')).mpr
  rw [← one_div]
  exact (one_div_le_one_div_of_le (by norm_num) hd).trans
    (le_trans (by norm_num) exp_one_gt_d9.le)

theorem SmallProbe.tail (hp : SmallProbe p) :
    ‖atom p - cut 62 (atom p)‖ ≤ 0.000001 := by
  let x := atom p - cut 62 (atom p)
  have hh := (hasSum_nat_add_iff' 62).mpr (coord_inner x x)
  have hz : (∑ n ∈ range 62,coord x n * coord x n / ((n:ℝ)+1)) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp only [x,coord_sub,cut_coord,ite_eq_left (mem_range.mp hi),sub_self,zero_mul,zero_div]
  rw [hz,sub_zero] at hh
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤0.78^2)
    (by norm_num)).mul_right (((0.78:ℝ)^2)^63)
  apply le_of_sq_le_sq _ (by norm_num)
  change ‖x‖^2 ≤ _
  rw [← real_inner_self_eq_norm_sq]
  refine (hasSum_le (fun n => ?_) hh hs).trans (by norm_num)
  have h₁ := sub_nonneg.mpr p.val.property.2
  have h₂ := pow_le_pow_left₀ h₁ hp (n+62+1)
  rw [show coord x (n+62) = (1-p.val.val)^(n+62+1) from by
    simp only [x,coord_sub,cut_coord,ite_eq_right (show ¬n+62<62 by omega),sub_zero,coord_atom]]
  refine (div_le_self (mul_self_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans
    ((mul_self_le_mul_self (pow_nonneg h₁ _) h₂).trans_eq ?_)
  rw [←sq,pow_right_comm,show n+62+1=n+63 by omega,pow_add]

#print axioms SmallProbe.tail
end Response.SATModel.Field
