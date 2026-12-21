module

public import SATEnergyFixedWindowReadback
public import SATEnergyFixedWindowDual
@[expose] public section

/-! Socket balance on the two complete labelled bare histories with
the actual public literal bits; no truncation and no atom assumption. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

open ReverseReport ReverseReport.Cavity

theorem full_edge_integral {f : Flag → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z,f z ∂edgeFlags) =
      ENNReal.ofReal (1/2) * ((∫⁻ w,f (flag (w,false)) ∂rootedClauseWarningLaw)+
        (∫⁻ w,f (flag (w,true)) ∂rootedClauseWarningLaw)) := by
  let G := f ∘ flag
  have hmG : Measurable G := hf.comp flag_m
  unfold edgeFlags
  rw [lintegral_map hf flag_m,fairBitLaw_as_measure,
    Measure.prod_smul_right,lintegral_smul_measure,smul_eq_mul]
  apply congrArg (fun x : ℝ≥0∞ => ENNReal.ofReal (1/2) * x)
  change (∫⁻ a,G a ∂rootedClauseWarningLaw.prod (Measure.dirac false+Measure.dirac true)) =
    (∫⁻ w,G (w,false) ∂rootedClauseWarningLaw)+(∫⁻ w,G (w,true) ∂rootedClauseWarningLaw)
  have hI : Measurable (fun b : Bool=>∫⁻ w,G (w,b) ∂rootedClauseWarningLaw) :=
    hmG.lintegral_prod_left'
  rw [lintegral_prod_symm' G hmG,lintegral_add_measure,lintegral_dirac' _ hI,lintegral_dirac' _ hI]

theorem flag_flip (f : Flag → ℝ≥0∞) :
    Flips (fun i w => f (vFlag false i w)) (fun i w => f (false,(vFlag true i w).2)) := by
  intro p r j
  apply congrArg f
  exact Prod.ext rfl (Prod.ext rfl
    (congrArg (fun x => x.2.2) (variablePortSymbol_swapSigns 0 p r j)).symm)

theorem full_palm : WholePalm := by
  intro f hf
  let F := fun s i w => f (vFlag s i w)
  have hm (s i) : Measurable (F s i) := hf.comp (vFlag_m s i)
  constructor
  · change (∫⁻ w,armSum false (F false) w + armSum true (F true) w ∂rootedVariableMarkedLaw) = _
    have hneg : (∫⁻ w,armSum false (F false) w ∂rootedVariableMarkedLaw) =
        ENNReal.ofReal Boundary.rate * ∫⁻ w,f (flag (w,false)) ∂rootedClauseWarningLaw :=
      (armSum_reflect (hm false) (fun i => hf.comp (measurable_const.prodMk
        (measurable_snd.comp (vFlag_m true i)))) (flag_flip f)).trans (exact_flag false hf)
    have hpos : (∫⁻ w,armSum true (F true) w ∂rootedVariableMarkedLaw) =
        ENNReal.ofReal Boundary.rate * ∫⁻ w,f (flag (w,true)) ∂rootedClauseWarningLaw :=
      (armSum_int true (hm true)).trans (exact_flag true hf)
    rw [lintegral_add_left (armSum_m false (hm false)),hneg,hpos,
      full_edge_integral hf,← mul_add,← mul_assoc]
    change ENNReal.ofReal (3*Boundary.density/2) * _ =
      ENNReal.ofReal (3*Boundary.density) * _ * _
    rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) Boundary.density_pos.le),
      div_eq_mul_one_div]
  · have hc (i : Fin 3) : Measurable (fun w => f (cFlag i w)) :=
      (hf.comp flag_m).comp (actualClauseSinglePort_preserving i).measurable
    have ht (i : Fin 3) : (∫⁻ w,f (cFlag i w) ∂actualClauseSignedWordBase) =
        ∫⁻ z,f z ∂edgeFlags := by
      rw [edgeFlags,lintegral_map hf flag_m]
      exact (actualClauseSinglePort_preserving i).lintegral_comp (hf.comp flag_m)
    rw [lintegral_finsetSum _ (fun i _ => hc i)]
    simp_rw [ht]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,intensity,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
    rw [mul_comm (ENNReal.ofReal 3) (ENNReal.ofReal Boundary.density),mul_assoc]
    norm_num

#print axioms full_palm
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
