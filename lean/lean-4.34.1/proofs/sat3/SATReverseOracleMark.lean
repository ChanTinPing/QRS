module

public import SATReverseOracleLift
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


theorem mark_bill (p : PairHalf) (ha : ValidMarkedHalf p.1) (hb : ValidMarkedHalf p.2)
    {f : Bool→Bool→ℝ} {C : ℝ} (hf : ∀ i j,|f i j| ≤ C) :
    (∫ r,f (rootWarning r.1) (rootWarning r.2) ∂pairKernel p) =
      pairBlend (p.1 0) (p.2 0) f := by
  let g := Prod.map rootWarning rootWarning
  have hg : Measurable g := rootWarning_measurable.prodMap rootWarning_measurable
  let _ : IsProbabilityMeasure (pairKernel p) := by unfold pairKernel; infer_instance
  have hm : Measurable (Function.uncurry f) := measurable_of_countable _
  have hi : Integrable (Function.uncurry f) ((pairKernel p).map g) :=
    Integrable.of_bound hm.aestronglyMeasurable C (.of_forall fun z=>by
      rw [Real.norm_eq_abs];exact hf z.1 z.2)
  have he (i j : Bool) : ((pairKernel p).map g).real {(i,j)} =
      bitMass (p.1 0).val i * bitMass (p.2 0).val j := by
    rw [Measure.real,Measure.map_apply hg (measurableSet_singleton _),
      show g ⁻¹' {(i,j)}=variableBitEvent i ×ˢ variableBitEvent j by
        ext z;simp [g,Prod.map,variableBitEvent],
      pair_bit p ha hb,(bareRound_actual p.1 ha.1).2.2,(bareRound_actual p.2 hb.1).2.2,
      ENNReal.toReal_ofReal (mul_nonneg (bitMass_mem (p.1 0).property i).1
        (bitMass_mem (p.2 0).property j).1)]
  change (∫ r,Function.uncurry f (g r) ∂pairKernel p) = _
  rw [←integral_map hg.aemeasurable hm.aestronglyMeasurable,integral_fintype hi,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,he,smul_eq_mul,Function.uncurry,bitMass,pairBlend,blend,
    Bool.false_eq_true,ite_true,ite_false]
  ring

#print axioms mark_bill
end Response.SATModel.ReverseReport.Cavity
