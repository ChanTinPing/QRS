module

public import SATMidBill
public import SATNullSchurTwoEndpoint
public import SATNullSchurThreeTail
@[expose] public section

/-! Recover the two actual scalar half-edge prices, with the precise
normalizations used for the finite Schur tests. -/

noncomputable section
namespace Response.SATSign.Middle
open SAT MeasureTheory
attribute [local instance] arm_prob

def price₂ (p : Param) := 4/(1-p.val)*nullSchurP₂ (1-p.val)
def price₃ (p : Param) := 4/(1-p.val)^3*nullSchurP₃ (1-p.val)

theorem residue (p : Param) : 1-p.val ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨sub_pos.mpr p.property.2,sub_le_self _ p.property.1⟩

theorem price₂_one (p : Param) : 1 ≤ price₂ p := by
  obtain ⟨hl,hu⟩ := residue p
  rw [price₂,div_mul_eq_mul_div,le_div_iff₀ hl,nullSchurP₂]
  linarith only [hu,sq_nonneg (1-p.val)]

theorem price₃_one (p : Param) : 1 ≤ price₃ p := by
  obtain ⟨hl,hu⟩ := residue p
  rw [price₃,div_mul_eq_mul_div,le_div_iff₀ (pow_pos hl _),nullSchurP₃]
  linarith only [mul_nonneg hl.le (sub_nonneg.mpr hu),hl,pow_nonneg hl.le 3,
    pow_le_one₀ hl.le hu (n := 3)]

private theorem left_residue (q : Place) (p : Param) :
    1-(move true q p).val = (1-p.val)*(1-q.1.val)/divisor q p := by
  change 1-numerator true q p/divisor q p = _
  rw [one_sub_div (divisor_pos _ _).ne']
  congr 1
  simp [numerator,linearNum,baseNum,divisor]
  ring

private theorem right_residue (q : Place) (p : Param) :
    1-(move false q p).val = (1-q.2.val)/divisor q p := by
  change 1-numerator false q p/divisor q p = _
  rw [one_sub_div (divisor_pos _ _).ne']
  congr 1
  simp [numerator,linearNum,baseNum,divisor]
  ring

private theorem both_two (q : Place) (p : Param) :
    tariff 2 price₂ p true q + tariff 2 price₂ p false q =
      4/(1-p.val) * nullSchurTwoRead (1-p.val) q.1.val q.2.val := by
  have hp := (residue p).1
  have hU := (residue q.1).1
  have hV := (residue q.2).1
  have hd := divisor_pos q p
  simp only [tariff,price₂,left_residue,right_residue,slope,scaleNum,
    Bool.false_eq_true,ite_false,ite_true,nullSchurTwoRead,sub_sub_cancel,
    show 1-p.val*q.2.val = divisor q p from rfl]
  field_simp

private theorem both_three (q : Place) (p : Param) :
    tariff 3 price₃ p true q + tariff 3 price₃ p false q =
      4/(1-p.val)^3 * nullSchurThreeRead (1-p.val) q.1.val q.2.val := by
  have hp := (residue p).1
  have hU := (residue q.1).1
  have hV := (residue q.2).1
  have hd := divisor_pos q p
  simp only [tariff,price₃,left_residue,right_residue,slope,scaleNum,
    Bool.false_eq_true,ite_false,ite_true,nullSchurThreeRead,sub_sub_cancel,
    show 1-p.val*q.2.val = divisor q p from rfl]
  rw [show 1 - (1-q.2.val)/divisor q p = (1-p.val)*q.2.val/divisor q p by
    rw [one_sub_div hd.ne']; congr 1; unfold divisor; ring]
  field_simp

theorem response_two (p : Param) :
    Integrable (both (tariff 2 price₂ p)) nullPriorArms ∧
    (∫ u, both (tariff 2 price₂ p) u ∂nullPriorArms) =
      4/(1-p.val)*nullSchurTwoResponse (1-p.val) := by
  have he : both (tariff 2 price₂ p) =ᵐ[nullPriorArms] fun u =>
      4/(1-p.val)*nullSchurTwoRead (1-p.val) (nullPriorValues u).1 (nullPriorValues u).2 := by
    filter_upwards [readArms_eq] with u hu
    rw [both,both_two,hu.1,hu.2]
  refine ⟨((nullSchurTwoRead_integrable (Set.Ioc_subset_Icc_self (residue p))).const_mul
    (4/(1-p.val))).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul]
  rfl

theorem response_three (p : Param) :
    Integrable (both (tariff 3 price₃ p)) nullPriorArms ∧
    (∫ u, both (tariff 3 price₃ p) u ∂nullPriorArms) =
      4/(1-p.val)^3*nullSchurThreeResponse (1-p.val) := by
  have he : both (tariff 3 price₃ p) =ᵐ[nullPriorArms] fun u =>
      4/(1-p.val)^3*nullSchurThreeRead (1-p.val) (nullPriorValues u).1 (nullPriorValues u).2 := by
    filter_upwards [readArms_eq] with u hu
    rw [both,both_three,hu.1,hu.2]
  refine ⟨((nullSchurThreeRead_integrable (Set.Ioc_subset_Icc_self (residue p))).const_mul
    (4/(1-p.val)^3)).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul]
  rfl

end Response.SATSign.Middle
