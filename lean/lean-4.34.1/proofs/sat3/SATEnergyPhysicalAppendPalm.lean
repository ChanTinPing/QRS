module

public import SATEnergyPhysicalMarkedEdgeLaw
public import SATEnergyActualPoissonLayerAE
public import SATEnergyActualDegreeTail
@[expose] public section

/-! Every statement holding almost surely under the actual stationary
bare law still holds when a distinguished opposite Poisson occurrence
is inserted. This is a genuine Palm size bias at a specified sign;
there is no conditioning on an exceptional continuous singleton. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter
namespace Response.SATModel.EnergyBridge

def actualAppendBare (w : WholeStar×WholeClauseHalf) : WholeHalf :=
  gatherStar (appendOpposite w.1 w.2)

theorem appendOpposite_measurable : Measurable (fun w : WholeStar×WholeClauseHalf=>appendOpposite w.1 w.2) := by
  let n := fun w : WholeStar×WholeClauseHalf => w.1.1.1
  have hn : Measurable n := countedDegreeNat_measurable.comp (measurable_fst.comp measurable_fst)
  let f (k : ℕ) (w : WholeStar×WholeClauseHalf) : CountedReport WholeClauseHalf :=
    ⟨k+1,Fin.lastCases w.2 (fun j : Fin k =>
      (pickCounted phantomWindow j.val false w.1.1,pickCounted phantomWindow j.val true w.1.1))⟩
  have hf (k : ℕ) : Measurable (f k) := by
    apply (measurable_sigma_mk_of (k+1)).comp
    apply Measurable.of_eval
    intro i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simpa [f] using (measurable_snd : Measurable (Prod.snd : WholeStar×WholeClauseHalf→WholeClauseHalf))
    · simp only [Fin.lastCases_castSucc]
      exact ((pickCounted_measurable phantomWindow j.val false).comp (measurable_fst.comp measurable_fst)).prodMk
        ((pickCounted_measurable phantomWindow j.val true).comp (measurable_fst.comp measurable_fst))
  let F : (WholeStar×WholeClauseHalf)×ℕ→CountedReport WholeClauseHalf := fun u=>f u.2 u.1
  have hFF : Measurable F := measurable_from_prod_countable_left (fun k=>hf k)
  have hF : Measurable (fun w => f (n w) w) := hFF.comp (measurable_id.prodMk hn)
  have he : (fun w : WholeStar×WholeClauseHalf=>appendOpposite w.1 w.2) =
      fun w=>(f (n w) w,w.1.2) := by
    funext w
    apply Prod.ext
    · apply congrArg (Sigma.mk (n w+1))
      funext i
      refine Fin.lastCases ?_ (fun j=>?_) i
      · trans w.2
        · exact Fin.lastCases_last
        · exact (Fin.lastCases_last (n:=w.1.1.1)
            (motive:=fun _=>WholeClauseHalf) (last:=w.2)
            (cast:=fun j=>(pickCounted phantomWindow j.val false w.1.1,
              pickCounted phantomWindow j.val true w.1.1))).symm
      · simp [pickCounted,n]
    · rfl
  rw [he]
  exact hF.prodMk (measurable_snd.comp measurable_fst)

theorem actualAppendBare_measurable : Measurable actualAppendBare :=
  gatherStar_measurable.comp appendOpposite_measurable

theorem appendOpposite_fixedLayer_map (k : ℕ) :
    Measure.map actualAppendBare
      (((arityLayer wholeChildPrior k).toMeasure.prod wholeStarArm.toMeasure).prod wholeChildPrior.toMeasure) =
      Measure.map (reconstructBareOpp (k+1))
        ((piReport wholeChildPrior.toMeasure (k+1)).prod wholeStarArm.toMeasure) := by
  let A := WholeClauseHalf
  let ν := wholeChildPrior.toMeasure
  let ρ := wholeStarArm.toMeasure
  let join := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1)=>A) (Fin.last k)
  have hj : MeasurePreserving join (piReport ν (k+1)) (ν.prod (piReport ν k)) :=
    measurePreserving_piFinSuccAbove _ _
  have hJ := MeasurePreserving.symm join hj
  have hR := (MeasurePreserving.symm (MeasurableEquiv.prodAssoc :
      (A × (Fin k→A)) × CountedReport A ≃ᵐ A × (Fin k→A) × CountedReport A)
      (measurePreserving_prodAssoc ν (piReport ν k) ρ)).comp
        (Measure.measurePreserving_swap (μ:=(piReport ν k).prod ρ) (ν:=ν))
  have hT := (measurePreserving_pair hJ (MeasurePreserving.id ρ)).comp hR
  let S : (Fin k→A)→CountedReport A := Sigma.mk (β:=fun a : ℕ=>Fin a→A) k
  have hS : MeasurePreserving S (piReport ν k) (arityLayer wholeChildPrior k).toMeasure :=
    ⟨measurable_sigma_mk_of k,rfl⟩
  have hE := measurePreserving_pair (measurePreserving_pair hS (MeasurePreserving.id ρ)) (MeasurePreserving.id ν)
  rw [← hE.map_eq,Measure.map_map actualAppendBare_measurable hE.measurable,
    ← hT.map_eq,Measure.map_map (reconstructBareOpp_measurable (k+1)) hT.measurable]
  congr 1
  funext w
  have he : join.symm (w.2,w.1.1) = Fin.lastCases w.2 w.1.1 := by
    apply join.injective
    rw [join.apply_symm_apply]
    apply Prod.ext
    · simp [join]
    · funext j
      simp [join,Fin.init]
  change gatherStar (⟨k+1,Fin.lastCases w.2 w.1.1⟩,w.1.2) =
    gatherStar (⟨k+1,join.symm (w.2,w.1.1)⟩,w.1.2)
  rw [he]

theorem actualAppendBare_quasiMeasurePreserving :
    QuasiMeasurePreserving actualAppendBare
      (wholeStarLaw.prod wholeChildPrior.toMeasure) wholeBareLaw := by
  refine ⟨actualAppendBare_measurable.aemeasurable,?_⟩
  let w := fun k=>ENNReal.ofReal (Response.ER.poissonMass (max Response.SATModel.Boundary.rate 0) k)
  change Measure.map actualAppendBare
    (((Measure.sum (fun k=> w k • (arityLayer wholeChildPrior k).toMeasure)).prod wholeStarArm.toMeasure).prod
      wholeChildPrior.toMeasure) ≪ wholeBareLaw
  rw [Measure.prod_sum_left,Measure.prod_sum_left,Measure.map_sum actualAppendBare_measurable.aemeasurable]
  intro S hS
  obtain ⟨T,hST,hmT,ht⟩ := exists_measurable_superset_of_null hS
  apply measure_mono_null hST
  rw [Measure.sum_apply _ hmT]
  have he (k : ℕ) : Measure.map actualAppendBare
      (((w k • (arityLayer wholeChildPrior k).toMeasure).prod wholeStarArm.toMeasure).prod
        wholeChildPrior.toMeasure) T=0 := by
    rw [Measure.prod_smul_left,Measure.prod_smul_left,
      Measure.map_smul _ actualAppendBare_measurable.aemeasurable,appendOpposite_fixedLayer_map,_root_.smul_apply]
    have hz := genuineLayer_absoluteContinuous (k+1) ht
    change Measure.map (reconstructBareOpp (k+1))
      ((piReport wholeChildPrior.toMeasure (k+1)).prod wholeStarArm.toMeasure) T=0 at hz
    rw [hz,smul_zero]
  simp only [he,tsum_zero]

#print axioms appendOpposite_fixedLayer_map
#print axioms actualAppendBare_quasiMeasurePreserving
end Response.SATModel.EnergyBridge
