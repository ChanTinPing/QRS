module

public import SATEnergyNestedActualWordReads
public import SATEnergyFullBareShapeDecoder
public import SATEnergyPoissonCampbellNonnegative
@[expose] public section

/-! Each right/left history of a physically real ordered arm is reconstructed
from its complete public bare shape. This holds simultaneously for all actual
slots, not by conditioning on a uniformly chosen isolated colour. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Filter ProbabilityTheory
namespace Response.SATModel.EnergyBridge

theorem countedReport_slots_ae {X : Type} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (d : ℝ)
    {P : X→Prop} (hP : MeasurableSet {x|P x}) (h : ∀ᵐ x ∂μ.toMeasure,P x) :
    ∀ᵐ w ∂(countedPoisson d μ).toMeasure,∀ j : Fin w.1,P (w.2 j) := by
  change ∀ᵐ w ∂Measure.sum (fun k => ENNReal.ofReal (Response.ER.poissonMass (max d 0) k) •
    (arityLayer μ k).toMeasure),_
  apply Measure.ae_sum_iff.2
  intro n
  have hLayer : ∀ᵐ w ∂(arityLayer μ n).toMeasure,∀ j : Fin w.1,P (w.2 j) := by
    have hp : Measurable (fun x=>P x) := measurableSet_setOfPred.mp hP
    have hOn : Measurable (fun w : CountedReport X => ∀ j : Fin w.1,P (w.2 j)) := by
      apply measurable_of_sigma_components
      intro k
      exact Measurable.forall (fun j : Fin k => hp.comp (measurable_pi_apply j))
    change ∀ᵐ w ∂Measure.map (fun x : Fin n→X=>(⟨n,x⟩ : CountedReport X)) (piReport μ.toMeasure n),_
    have hMk : Measurable (fun x : Fin n→X=>(⟨n,x⟩ : CountedReport X)) :=
      measurable_sigma_mk_of n
    apply (ae_map_iff hMk.aemeasurable hOn.setOf).2
    change ∀ᵐ x ∂piReport μ.toMeasure n,∀ j : Fin n,P (x j)
    apply ae_all_iff.2
    intro j
    exact (measurePreserving_eval (fun _ : Fin n=>μ.toMeasure) j).quasiMeasurePreserving.ae h
  exact Measure.ae_smul_measure hLayer _

theorem actualWholeStar_children_decodable {g : BareShapeStream→WholeHalf} (hg : Measurable g)
    (hG : ∀ᵐ x ∂wholeBareLaw,g (literalBareStream x)=x) :
    ∀ᵐ p ∂wholeStarLaw, ∀ s : Bool, ∀ j : Fin (originalSignArm p s).1,
      g (literalBareStream ((originalSignArm p s).2 j).1)=((originalSignArm p s).2 j).1 ∧
      g (literalBareStream ((originalSignArm p s).2 j).2)=((originalSignArm p s).2 j).2 := by
  let P := fun x : WholeClauseHalf=>
    g (literalBareStream x.1)=x.1 ∧ g (literalBareStream x.2)=x.2
  have hX : MeasurableSet {x : WholeHalf|g (literalBareStream x)=x} :=
    measurableSet_eq_fun (hg.comp literalBareStream_measurable) measurable_id
  have hP : MeasurableSet {x|P x} := (hX.preimage measurable_fst).inter (hX.preimage measurable_snd)
  have hp : ∀ᵐ x ∂wholeChildPrior.toMeasure,P x := by
    change ∀ᵐ x ∂wholeBareLaw.prod wholeBareLaw,P x
    exact (Measure.quasiMeasurePreserving_fst.ae hG).and (Measure.quasiMeasurePreserving_snd.ae hG)
  have hA := countedReport_slots_ae wholeChildPrior Boundary.rate hP hp
  change ∀ᵐ p ∂wholeStarArm.toMeasure.prod wholeStarArm.toMeasure,_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hA,
    Measure.quasiMeasurePreserving_snd.ae hA] with p h₁ h₂
  intro s j
  cases s
  · exact h₂ j
  · exact h₁ j

#print axioms countedReport_slots_ae
#print axioms actualWholeStar_children_decodable
end Response.SATModel.EnergyBridge
