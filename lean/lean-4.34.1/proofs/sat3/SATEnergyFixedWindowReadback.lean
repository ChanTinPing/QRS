module

public import SATEnergyFixedWindowRein
public import SATEnergyWholePalmGoal
@[expose] public section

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

private theorem constant_address (G : LiteralEdgeWorld → ℝ≥0∞) :
    (fun w => addressAverage (fun _ => G) w) = G := by
  funext w
  simp only [addressAverage,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←mul_assoc,ENNReal.inv_mul_cancel (by simp) (by simp),one_mul]

private theorem flag_layer (s : Bool) (f : Flag → ℝ≥0∞) (n : ℕ) :
    let μ := (wholeChildPrior.toMeasure.prod (piReport wholeChildPrior.toMeasure n)).prod wholeStarArm.toMeasure
    (∫⁻ z, ∑ i : Fin (n+1), physRestore (fun i w => f (s,(vFlag true i w).2)) n i z ∂μ) =
    ∫⁻ z, ∑ _i : Fin (n+1),
      ∫⁻ r, f (flag ((restoredBareOfLayer n z, r),s))
        ∂clauseLegalMeasure (restoredBareOfLayer n z) ∂μ := by
  dsimp only
  apply lintegral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun i => readback n i s)] with z hz
  apply Finset.sum_congr rfl
  intro i _
  unfold physRestore
  apply lintegral_congr_ae
  filter_upwards [hz i] with r hr
  exact congrArg f hr

theorem exact_flag (s : Bool) {f : Flag → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p,physTotal (fun i w=>f (s,(vFlag true i w).2)) p ∂wholeStarLaw) =
    ENNReal.ofReal Boundary.rate * ∫⁻ w,f (flag (w,s)) ∂rootedClauseWarningLaw := by
  let g : ℕ → RootVariableWorld → ℝ≥0∞ := fun i w => f (s,(vFlag true i w).2)
  let G : LiteralEdgeWorld → ℝ≥0∞ := fun w => f (flag (w,s))
  have hg (i : ℕ) : Measurable (g i) := hf.comp (measurable_const.prodMk
    (measurable_snd.comp (vFlag_m true i)))
  have hG : Measurable G := hf.comp (flag_m.comp (measurable_id.prodMk measurable_const))
  let weight (n : ℕ) (v : ℝ≥0∞) : ℝ≥0∞ :=
    ENNReal.ofReal (Response.ER.poissonMass Boundary.rate n) * (((n+1:ℕ):ℝ≥0∞)⁻¹ * v)
  let μ (n : ℕ) :=
    (wholeChildPrior.toMeasure.prod (piReport wholeChildPrior.toMeasure n)).prod wholeStarArm.toMeasure
  let left (n : ℕ) : ℝ≥0∞ := ∫⁻ z, ∑ i : Fin (n+1), physRestore g n i z ∂μ n
  let right (n : ℕ) : ℝ≥0∞ := ∫⁻ z, ∑ _i : Fin (n+1),
    ∫⁻ r, G (restoredBareOfLayer n z, r) ∂clauseLegalMeasure (restoredBareOfLayer n z) ∂μ n
  have hLeft : (∫⁻ p, physTotal g p ∂wholeStarLaw) =
      ENNReal.ofReal Boundary.rate * (∑' n, weight n (left n)) := physPalm g hg
  have hRight : (∫⁻ w, addressAverage (fun _ => G) w ∂rootedClauseWarningLaw) =
      (∑' n, weight n (right n)) := edge_uniform_address_unfold (fun _ => hG)
  have hA : (∫⁻ w, addressAverage (fun _ => G) w ∂rootedClauseWarningLaw) =
      (∫⁻ w, G w ∂rootedClauseWarningLaw) :=
    congrArg (fun H : LiteralEdgeWorld → ℝ≥0∞ => ∫⁻ w, H w ∂rootedClauseWarningLaw)
      (constant_address G)
  have hSeries : (∑' n, weight n (left n)) = ∑' n, weight n (right n) :=
    tsum_congr (fun n => congrArg (weight n) (flag_layer s f n))
  exact hLeft.trans (congrArg (fun b : ℝ≥0∞ => ENNReal.ofReal Boundary.rate * b)
    (hSeries.trans (hRight.symm.trans hA)))

#print axioms exact_flag
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
