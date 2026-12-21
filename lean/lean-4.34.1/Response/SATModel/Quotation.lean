module

public import Response.SATModel.FeeTruth
public import Response.SATModel.Accumulation
public import Response.SATModel.Billed
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

theorem collapsed (b : Bool) :
    (paidTotal b:ℝ)/quoteUnit = ∑ k ∈ range 73,tariff k * actualFee (balance b) k 861 := by
  rw [paidTotal,sumZ_eq,Int.cast_sum,sum_div]
  apply sum_congr rfl
  intro k _
  rw [paidColumn,Int.cast_mul,quoteUnit,Nat.cast_mul,Nat.cast_pow,tariff,actualFee,
    div_mul_div_comm]

theorem rounded (b : Bool) (hs : ∑ i ∈ range 861, |realMass (balance b) i| ≤ 2) :
    |(paidTotal b:ℝ)/quoteUnit - bill (realMass (balance b)) 861 approxCharge| ≤
      20/10^42 := by
  have hw (i : ℕ) (hi : i < 861) : |realMass (balance b) i| ≤ 2 :=
    (single_le_sum (f:=fun k => |realMass (balance b) k|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr hi)).trans hs
  rw [collapsed,bill_split,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (div_le_div_of_nonneg_right tariff_size (by norm_num : (0:ℝ) ≤ 10^42))
  rw [sum_div]
  apply sum_le_sum
  intro k hk
  have hv := (accumulated_fee (Nat.le_of_lt_succ (mem_range.mp hk)) le_rfl hw).2
  rw [←mul_sub,abs_mul,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (hv.trans (by norm_num)) (abs_nonneg _)

theorem unit_count : quoteUnit = 329433815822280608811091310447580568449362664055392902215090960580609737661780506688115953436801451258503491035813938769249133350415679015103433035580614783209225039581282387435553029673613230746412932436664193791021686884306780160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel

theorem self_value : (paidTotal false:ℝ)/quoteUnit ∈
    Set.Icc (0.78970001563865215:ℝ) 0.78970001563865217 := by
  rw [exact_self,unit_count];constructor <;> norm_num

theorem pair_value : (paidTotal true:ℝ)/quoteUnit ≤ 2/10^28 := by
  rw [exact_pair,unit_count];norm_num

#print axioms self_value
#print axioms pair_value
#print axioms rounded
end Response.SATModel.Field.Mesh
