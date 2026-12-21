module

public import SATMidLattice
@[expose] public section

/-! A real reproducing kernel for the elementary moment rays. -/

noncomputable section
namespace Response.SATSign.Middle
open SAT
open Observation (coeff)
open scoped RealInnerProductSpace Topology

abbrev Param := Set.Ico (0:ℝ) 1
abbrev Place := Param × Param
def atom (r : Place) := ray r.1.property r.2.property

theorem atom_coord (r : Place) (i : Index) :
    atom r i = root i * generator i r.1.val r.2.val := rfl

theorem pair_lt (x y : Param) : x.val*y.val < 1 :=
  (mul_le_of_le_one_right x.property.1 y.property.2.le).trans_lt x.property.2

private def mid (x y : Param) : Param :=
  ⟨Real.sqrt (x.val*y.val),Real.sqrt_nonneg _,by
    exact (Real.sqrt_lt' zero_lt_one).mpr (by simpa using pair_lt x y)⟩

private theorem mid_sq (x y : Param) : (mid x y).val ^ 2 = x.val*y.val :=
  Real.sq_sqrt (mul_nonneg x.property.1 y.property.1)

theorem atom_inner (r s : Place) :
    ⟪atom r,atom s⟫ = 2/((1-r.2.val*s.2.val)^3*(1-r.1.val*s.1.val)) := by
  have hs := gen_norm (mid r.1 s.1).property (mid r.2 s.2).property
  rw [mid_sq,mid_sq] at hs
  apply (has_inner (atom r) (atom s)).unique
  refine hs.congr_fun fun i => ?_
  rw [atom_coord,atom_coord,show coeff i.1 = root i ^ 2 from (root_sq i).symm]
  simp only [generator,mul_pow,← pow_mul,Nat.mul_comm i.1 2,Nat.mul_comm i.2 2]
  rw [pow_mul (mid r.2 s.2).val,pow_mul (mid r.1 s.1).val,mid_sq,mid_sq,mul_pow,mul_pow]
  ring

theorem atom_norm (r : Place) :
    ‖atom r‖ ^ 2 = 2/((1-r.2.val^2)^3*(1-r.1.val^2)) := by
  rw [← real_inner_self_eq_norm_sq,atom_inner,sq,sq]

theorem atom_pos (r : Place) : 0 < ‖atom r‖ := by
  have h : 0 < ‖atom r‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,atom_inner]
    exact div_pos (by norm_num) (mul_pos (pow_pos (sub_pos.mpr (pair_lt _ _)) _)
      (sub_pos.mpr (pair_lt _ _)))
  exact lt_of_le_of_ne (norm_nonneg _) (sq_pos_iff.mp h).symm

theorem atom_cont : Continuous atom := by
  have h (f g : Place → Place) (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun r => ⟪atom (f r),atom (g r)⟫) := by
    simp_rw [atom_inner]
    have hf2 : Continuous (fun r : Place => (f r).2.val) :=
      continuous_subtypeVal.comp (continuous_snd.comp hf)
    have hg2 : Continuous (fun r : Place => (g r).2.val) :=
      continuous_subtypeVal.comp (continuous_snd.comp hg)
    have hf1 : Continuous (fun r : Place => (f r).1.val) :=
      continuous_subtypeVal.comp (continuous_fst.comp hf)
    have hg1 : Continuous (fun r : Place => (g r).1.val) :=
      continuous_subtypeVal.comp (continuous_fst.comp hg)
    have hd : Continuous (fun r : Place =>
        (1-(f r).2.val*(g r).2.val)^3 * (1-(f r).1.val*(g r).1.val)) :=
      ((continuous_const.sub (hf2.mul hg2)).pow 3).mul (continuous_const.sub (hf1.mul hg1))
    have hn (r : Place) :
        (1-(f r).2.val*(g r).2.val)^3 * (1-(f r).1.val*(g r).1.val) ≠ 0 :=
      (mul_pos (pow_pos (sub_pos.mpr (pair_lt (f r).2 (g r).2)) 3)
        (sub_pos.mpr (pair_lt (f r).1 (g r).1))).ne'
    have hc : Continuous (fun _ : Place => (2 : ℝ)) := continuous_const
    exact hc.div hd hn
  refine continuous_iff_continuousAt.mpr fun s => ?_
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have he : Continuous (fun r => ‖atom r - atom s‖ ^ 2) := by
    simp_rw [norm_sub_sq_real,← real_inner_self_eq_norm_sq]
    exact ((h id id continuous_id continuous_id).sub
      (continuous_const.mul (h id (fun _ => s) continuous_id continuous_const))).add continuous_const
  simpa only [Real.sqrt_sq (norm_nonneg _),sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    Real.sqrt_zero] using he.sqrt.tendsto s

end Response.SATSign.Middle
