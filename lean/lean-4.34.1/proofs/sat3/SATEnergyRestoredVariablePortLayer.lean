module

public import SATEnergyWholeEdgeLastWord
public import SATEnergyJointPhysicalHistoryReindex
public import SATEnergyOrderedNamedCampbell
public import SATEnergyActualPositiveWordPalm
@[expose] public section

/-! At a fixed original positive arm layer, the forward word from a
selected complete edge is exactly the physical root word with the parent
reinstalled at its original position. This statement preserves all
neighbor marks and the position required by the actual word observer. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter Finset
namespace Response.SATModel.EnergyBridge

def positiveArmLayerLaw (k : ℕ) : Measure (OldArmLayer k) :=
  (piReport wholeChildPrior.toMeasure k).prod wholeStarArm.toMeasure

theorem positiveArmLayer_rebuild_absoluteContinuous (k : ℕ) :
    Measure.map (starFromLayer k) (positiveArmLayerLaw k) ≪ wholeStarLaw := by
  let c := fun n => ENNReal.ofReal (Response.ER.poissonMass (max Boundary.rate 0) n)
  let L := fun n => Measure.map (starFromLayer n) (positiveArmLayerLaw n)
  have he : wholeStarLaw=Measure.sum (fun n=>c n • L n) := by
    ext S hS
    let f : WholeStar→ℝ≥0∞ := S.indicator 1
    have hf : Measurable f := measurable_const.indicator hS
    rw [← lintegral_indicator_one hS,actualStar_integral_positive_layers hf,Measure.sum_apply _ hS]
    apply tsum_congr
    intro n
    change c n*(∫⁻ x,f (starFromLayer n x) ∂positiveArmLayerLaw n)=_
    rw [← lintegral_map hf (starFromLayer_measurable n),
      show (∫⁻ x,f x ∂L n)=L n S from lintegral_indicator_one hS,
      _root_.smul_apply,smul_eq_mul]
  intro S hz
  rw [he] at hz
  have hz' : c k * L k S=0 := le_antisymm ((Measure.le_sum (fun n=>c n • L n) k S).trans_eq hz) bot_le
  have hc : c k≠0 := (positivePhysicalPoissonWeight k).ne'
  exact (mul_eq_zero.mp hz').resolve_left hc

theorem deletedInput_fromOrderedLayer_ae {P : WholeStar×WholeClauseHalf→Prop}
    (h : ∀ᵐ b ∂wholeStarLaw.prod wholeChildPrior.toMeasure,P b) (n : ℕ) :
    ∀ᵐ w ∂(wholeChildPrior.toMeasure.prod (piReport wholeChildPrior.toMeasure n)).prod wholeStarArm.toMeasure,
      P (starFromLayer n (w.1.2,w.2),w.1.1) := by
  let μ := wholeChildPrior.toMeasure
  let η := piReport wholeChildPrior.toMeasure n
  let τ := wholeStarArm.toMeasure
  have hSwap := (Measure.measurePreserving_swap (μ:=μ) (ν:=η.prod τ)).comp
    (measurePreserving_prodAssoc μ η τ)
  have hp : ∀ᵐ w ∂(η.prod τ).prod μ,P (starFromLayer n w.1,w.2) := by
    have hQ : QuasiMeasurePreserving (Prod.map (starFromLayer n) id)
        ((η.prod τ).prod μ) (wholeStarLaw.prod μ) := by
      refine ⟨((starFromLayer_measurable n).prodMap measurable_id).aemeasurable,?_⟩
      rw [← Measure.map_prod_map _ _ (starFromLayer_measurable n) measurable_id,Measure.map_id]
      exact (positiveArmLayer_rebuild_absoluteContinuous n).prod Measure.AbsolutelyContinuous.rfl
    exact QuasiMeasurePreserving.ae hQ h
  exact hSwap.quasiMeasurePreserving.ae hp

def appendedLayer (n : ℕ) (w : OldArmLayer n) (e : WholeClauseHalf) : OldArmLayer (n+1) :=
  (fun i => rawClauseAt i.val (appendOpposite (starFromLayer n w) e).1,
    (appendOpposite (starFromLayer n w) e).2)

theorem appendedLayer_shape (n : ℕ) (w : OldArmLayer n) (e : WholeClauseHalf) :
    appendedLayer n w e=(Fin.lastCases (motive:=fun _=>WholeClauseHalf) e w.1,w.2) := by
  apply Prod.ext
  · funext i
    have hi : i.val<n+1 := i.isLt
    change rawClauseAt i.val (⟨n+1,Fin.lastCases (motive:=fun _=>WholeClauseHalf) e w.1⟩ : CountedReport WholeClauseHalf)
      = Fin.lastCases (motive:=fun _=>WholeClauseHalf) e w.1 i
    simp [rawClauseAt,pickCounted,hi]
  · rfl

theorem appendedLayer_star (n : ℕ) (w : OldArmLayer n) (e : WholeClauseHalf) :
    starFromLayer (n+1) (appendedLayer n w e)=appendOpposite (starFromLayer n w) e := by
  rw [appendedLayer_shape]
  rfl

theorem appendedLayer_measurable (n : ℕ) :
    Measurable (fun p : OldArmLayer n × WholeClauseHalf => appendedLayer n p.1 p.2) := by
  let S := fun p : OldArmLayer n × WholeClauseHalf=> appendOpposite (starFromLayer n p.1) p.2
  have hS : Measurable S := appendOpposite_measurable.comp
    (((starFromLayer_measurable n).comp measurable_fst).prodMk measurable_snd)
  exact (Measurable.of_eval (fun (i : Fin (n+1)) =>
    (rawClauseAt_measurable i.val).comp (measurable_fst.comp hS))).prodMk (measurable_snd.comp hS)

def restoredLayerJoint (n : ℕ) (π : Equiv.Perm (Fin n)) (w : OldArmLayer n × MarkedPath) :
    RootVariableWorld :=
  (starFromLayer n (reindexLayer n π w.1),
      actualHistoryReindex (starFromLayer n w.1) π w.2)

theorem restoredLayerJoint_measurable (n : ℕ) (π : Equiv.Perm (Fin n)) :
    Measurable (restoredLayerJoint n π) := by
  have h : Measurable (fun w : OldArmLayer n × MarkedPath=>
      starFromLayer n (reindexLayer n π w.1)) :=
    ((starFromLayer_measurable n).comp (reindexLayer_measurable n π)).comp measurable_fst
  exact h.prodMk (actualHistoryReindex_onLayer_measurable n π)

abbrev JointLayerInput (n : ℕ) :=
  ((WholeClauseHalf×(Fin n→WholeClauseHalf))×CountedReport WholeClauseHalf)×MarkedTriple

def restorePair (n : ℕ) (w : JointLayerInput n) : OldArmLayer n × WholeClauseHalf :=
  ((w.1.1.2,w.1.2),w.1.1.1)

theorem restorePair_measurable (n : ℕ) : Measurable (restorePair n) := by
  have hL : Measurable (fun w : JointLayerInput n=>(w.1.1.2,w.1.2)) :=
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd).comp measurable_fst
  have he : Measurable (fun w : JointLayerInput n=>w.1.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_fst)
  exact hL.prodMk he

def restoreJointInput (n : ℕ) (w : JointLayerInput n) :
    (WholeStar × WholeClauseHalf) × MarkedTriple :=
  ((starFromLayer n (restorePair n w).1,(restorePair n w).2),w.2)

theorem restoreJointInput_measurable (n : ℕ) : Measurable (restoreJointInput n) := by
  have h := restorePair_measurable n
  have hp := (starFromLayer_measurable n).comp (measurable_fst.comp h)
  have hr : Measurable (fun w : JointLayerInput n=>w.2) := measurable_snd
  exact (hp.prodMk (measurable_snd.comp h)).prodMk hr

def restoreLayerInput (n : ℕ) (w : JointLayerInput n) :
    OldArmLayer (n+1) × MarkedPath :=
  (appendedLayer n (restorePair n w).1 (restorePair n w).2,
    graftSelectedEdge (restoreJointInput n w).1.1 (restoreJointInput n w).1.2
      (restoreJointInput n w).2)

theorem restoreLayerInput_measurable (n : ℕ) : Measurable (restoreLayerInput n) := by
  have hj := (appendedLayer_measurable n).comp (restorePair_measurable n)
  have hr := graftSelectedEdge_joint_measurable.comp (restoreJointInput_measurable n)
  exact hj.prodMk hr

def restoredLayerVarWorld (n : ℕ) (j : Fin (n+1)) : JointLayerInput n → RootVariableWorld :=
  restoredLayerJoint (n+1) (moveLastIndex j).symm ∘ restoreLayerInput n

theorem restoredLayerVarWorld_measurable (n : ℕ) (j : Fin (n+1)) :
    Measurable (restoredLayerVarWorld n j) :=
  (restoredLayerJoint_measurable (n+1) (moveLastIndex j).symm).comp (restoreLayerInput_measurable n)

theorem restoredLayerVarWorld_eq (n : ℕ) (j : Fin (n+1))
    (w : ((WholeClauseHalf×(Fin n→WholeClauseHalf))×CountedReport WholeClauseHalf)×MarkedTriple) :
    restoredLayerVarWorld n j w =
      let p := starFromLayer n (w.1.1.2,w.1.2)
      let e := w.1.1.1
      let q := appendOpposite p e
      let π := (moveLastIndex j).symm
      (reindexOppStar q π,actualHistoryReindex q π (graftSelectedEdge p e w.2)) := by
  dsimp only [restoredLayerVarWorld, Function.comp_apply, restoredLayerJoint, restoreLayerInput,
    restoreJointInput, restorePair]
  rw [appendedLayer_shape]
  rfl

#print axioms deletedInput_fromOrderedLayer_ae
#print axioms restoredLayerVarWorld_measurable
end Response.SATModel.EnergyBridge
