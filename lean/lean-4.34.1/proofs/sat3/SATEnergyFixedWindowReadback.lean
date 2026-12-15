import SATEnergyFixedWindowRein
import SATEnergyWholePalmGoal

/-! Every restored root, at its actual named position, has the
untruncated selected edge bare triple and its own two warning bits. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

open ReverseReport ReverseReport.Cavity

theorem flag_m : Measurable flag := measurable_snd.prodMk
  ((measurable_fst.comp measurable_fst).prodMk (literalEdgeBits_measurable.comp measurable_fst))
theorem vFlag_m (s : Bool) (i : ℕ) : Measurable (vFlag s i) := measurable_const.prodMk
  (((variablePortBare_measurable s i).comp measurable_fst).prodMk (variablePortBits_measurable s i))

theorem readback (n : ℕ) (i : Fin (n+1)) (s : Bool) :
    ∀ᵐ z ∂(wholeChildPrior.toMeasure.prod (piReport wholeChildPrior.toMeasure n)).prod wholeStarArm.toMeasure,
      ∀ᵐ r ∂clauseLegalMeasure (restoredBareOfLayer n z),
        (s,(vFlag true i.val (restoredLayerVarWorld n i (z,r))).2) =
          flag ((restoredBareOfLayer n z,r),s) := by
  filter_upwards [restoredPositiveNamedColour_actual 0 n i] with z hz
  filter_upwards [hz] with r hr
  let p := starFromLayer n (z.1.2,z.2)
  let q := appendOpposite p z.1.1
  let u := graftSelectedEdge p z.1.1 r
  let π := (moveLastIndex i).symm
  let a := reindexOppStar q π
  let b := actualHistoryReindex q π u
  rw [restoredLayerVarWorld_eq] at hr ⊢
  have hh := namedPositiveWord_label_at 0 a b i
  change atPortLabel (actualVariableNamedRead 0 ((a,b),z.2.1+i.val)) =
    variablePortSymbol 0 true i.val (a,b) at hh
  have he := congrArg (fun x => x.2.2) (hh.symm.trans hr)
  exact Prod.ext rfl (Prod.ext (restoredVariablePortBare n (z.1.2,z.2) z.1.1 i) he)

theorem exact_flag (s : Bool) {f : Flag → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p,physTotal (fun i w=>f (s,(vFlag true i w).2)) p ∂wholeStarLaw) =
    ENNReal.ofReal Boundary.rate * ∫⁻ w,f (flag (w,s)) ∂rootedClauseWarningLaw := by
  let g := fun i w=>f (s,(vFlag true i w).2)
  have hg (i) : Measurable (g i) := hf.comp (measurable_const.prodMk
    (measurable_snd.comp (vFlag_m true i)))
  have he : Measurable (fun w : LiteralEdgeWorld=>f (flag (w,s))) :=
    hf.comp (flag_m.comp (measurable_id.prodMk measurable_const))
  have hA : (fun w => addressAverage (fun _ w=>f (flag (w,s))) w) =
      (fun w : LiteralEdgeWorld => f (flag (w,s))) := by
    funext w
    simp only [addressAverage,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [←mul_assoc,ENNReal.inv_mul_cancel (by simp) (by simp),one_mul]
  rw [physPalm g hg,← show (∫⁻ w,addressAverage (fun _ w=>f (flag (w,s))) w ∂rootedClauseWarningLaw) =
      (∫⁻ w,f (flag (w,s)) ∂rootedClauseWarningLaw) from by rw [hA],
    edge_uniform_address_unfold (F:=fun _ w=>f (flag (w,s))) (fun _ => he)]
  congr 1
  apply tsum_congr
  intro n
  congr 1
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun i => readback n i s)] with z hz
  apply Finset.sum_congr rfl
  intro i _
  apply lintegral_congr_ae
  filter_upwards [hz i] with r hr
  exact congrArg f hr

#print axioms exact_flag
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
