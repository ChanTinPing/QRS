module

public import SATReverseOddShapes
@[expose] public section

noncomputable section
open scoped Classical ENNReal BigOperators
open Set Finset MeasureTheory Response.ER Response.SAT
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

theorem pairedResample_byShape_eq (n : ℕ) :
    actualPairedResample_byShape n=actualNamedPairedResample n := by
  let ρ := Boundary.prior.toMeasure
  let K (s : BareShape n) (l : ShapeLeaves n s) (p : (ShapeLeaves n s→UnitInterval)×UnitInterval) :=
    ENNReal.ofReal (bernRootSq (fixedRootScalar n s p.1)
      (fixedRootScalar n s (Function.update p.1 l p.2)))
  let W (s : BareShape n) := fun p : (ShapeLeaves n s→UnitInterval)×UnitInterval => ∑ l,K s l p
  have hkM (s : BareShape n) (l : ShapeLeaves n s) : Measurable (K s l) := by
    have hf := fixedRootScalar_measurable n s
    have hA := hf.comp (measurable_fst : Measurable (Prod.fst : (ShapeLeaves n s→UnitInterval)×UnitInterval → _))
    have hU : Measurable (fun p : (ShapeLeaves n s→UnitInterval)×UnitInterval =>
      Function.update p.1 l p.2) := measurable_update'
    have hB := hf.comp hU
    unfold K bernRootSq
    fun_prop
  have wM (s : BareShape n) : Measurable (W s) :=
    Finset.measurable_sum _ (fun i _ => hkM s i)
  have hYM (s : BareShape n) :
      Measurable (fun y : UnitInterval => ∫⁻ v,W s (v,y) ∂fixedFrontier n s) :=
    (wM s).lintegral_prod_left'
  unfold actualPairedResample_byShape actualNamedPairedResample
  change (∑' s : BareShape n,actualShapeMass n s*(∑ j,singleLeafFee ρ (fixedRootScalar n s) j)) =
    ∫⁻ y,∑' s : BareShape n,actualShapeMass n s*(∫⁻ v,W s (v,y) ∂fixedFrontier n s) ∂ρ
  have hsplit := lintegral_tsum (μ:=ρ) (f:=fun s : BareShape n => fun y : UnitInterval =>
    actualShapeMass n s*(∫⁻ v,W s (v,y) ∂fixedFrontier n s))
    (fun s => (measurable_const.mul (hYM s)).aemeasurable)
  rw [hsplit]
  apply congrArg tsum
  funext s
  rw [lintegral_const_mul _ (hYM s),← lintegral_prod_symm' (W s) (wM s)]
  congr 1
  unfold W
  rw [lintegral_finsetSum _ (fun l _ => hkM s l)]
  rfl

theorem actualOddResample_summable : Summable (fun n => (actualOddResample n).toReal) := by
  obtain ⟨C,hC,h⟩ := actualPairedResample_geometric
  have hodd (n : ℕ) : actualOddResample n ≤
      ENNReal.ofReal (2*(C*(999/1000:ℝ)^(n+1))) := by
    refine (actualOddResample_bound n).trans ?_
    rw [pairedResample_byShape_eq,actualNamedPairedResample_eq,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat]
    exact mul_le_mul' le_rfl (h (n+1))
  refine Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) (fun n => ?_)
    (((summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤999/1000)
      (by norm_num : (999/1000:ℝ)<1)).mul_left (2*(C*(999/1000:ℝ)))))
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hodd n)
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (mul_nonneg hC
    (pow_nonneg (by norm_num) _)))] at hh
  convert hh using 1
  rw [pow_succ]
  ring

#print axioms pairedResample_byShape_eq
#print axioms actualOddResample_summable
end Response.SATModel.ReverseReport

