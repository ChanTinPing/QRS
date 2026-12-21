module

public import SATEnergyActualSideMark
public import SATEnergyWeightedSlotRecord
@[expose] public section

/-! One true signed Poisson arm accepts an arbitrary nonnegative
leaf burden and bounded or unbounded measurable root test. The marked
child is not replaced by an independent scalar output: its entire
burden is retained before integrating out the other slots. -/
set_option maxHeartbeats 360000


noncomputable section
open scoped Classical ENNReal
open MeasureTheory Set Response.ER Response.SAT
namespace Response.SATModel.EnergyBridge

variable {X : Type} [MeasurableSpace X] (P : ProbabilityMeasure X)

def weightedSlotOne (f : X→UnitInterval) (B : X→ℝ≥0∞) (negative : Bool) (H : UnitInterval→ℝ≥0∞)
    (p : (X×X)×(PhysicalArmPacket X×PhysicalArmPacket X)) : ℝ≥0∞ :=
  B p.1.1 *
    actualWeightedSlot negative H (f p.1.1) (f p.1.2,fieldArmRead f p.2.1,fieldArmRead f p.2.2)

def weightedSlotBoth (f : X→UnitInterval) (B : X→ℝ≥0∞) (negative : Bool) (H : UnitInterval→ℝ≥0∞)
    (p : (X×X)×(PhysicalArmPacket X×PhysicalArmPacket X)) : ℝ≥0∞ :=
  weightedSlotOne f B negative H p+weightedSlotOne f B negative H (p.1.swap,p.2)

theorem weightedSlotOne_measurable {f : X→UnitInterval} (hf : Measurable f)
    {B : X→ℝ≥0∞} (hB : Measurable B) (negative : Bool) {H : UnitInterval→ℝ≥0∞} (hH : Measurable H) :
    Measurable (weightedSlotOne f B negative H) := by
  let C := PhysicalArmPacket X
  let R := (X×X)×(C×C)
  let a : R→X := fun p => p.1.1
  let b : R→X := fun p => p.1.2
  let ap : R→C := fun p => p.2.1
  let am : R→C := fun p => p.2.2
  have ha : Measurable a := measurable_fst.fst
  have hb : Measurable b := measurable_fst.snd
  have hp : Measurable ap := measurable_snd.fst
  have hm : Measurable am := measurable_snd.snd
  let read := fieldArmRead f
  have hr : Measurable read := fieldArmRead_measurable hf
  let ψ : R→UnitInterval×(UnitInterval×(UnitInterval×UnitInterval)) :=
    fun p => (f (a p),f (b p),read (ap p),read (am p))
  have hA : Measurable (fun p : R => read (ap p)) := hr.comp hp
  have hM : Measurable (fun p : R => read (am p)) := hr.comp hm
  have hfb : Measurable (fun p : R => f (b p)) := hf.comp hb
  have hfa : Measurable (fun p : R => f (a p)) := hf.comp ha
  have hψ : Measurable ψ := hfa.prodMk (hfb.prodMk (hA.prodMk hM))
  have hleft : Measurable (fun p : R => B (a p)) := hB.comp ha
  have hright : Measurable (fun p : R => actualWeightedSlot negative H (ψ p).1 (ψ p).2) := by
    have ht := actualWeightedSlot_measurable negative H hH
    exact ht.comp hψ
  change Measurable (fun p : R => B (a p)*actualWeightedSlot negative H (ψ p).1 (ψ p).2)
  exact hleft.mul hright

theorem weightedSlotBoth_measurable {f : X→UnitInterval} (hf : Measurable f)
    {B : X→ℝ≥0∞} (hB : Measurable B) (negative : Bool) {H : UnitInterval→ℝ≥0∞} (hH : Measurable H) :
    Measurable (weightedSlotBoth f B negative H) :=
  (weightedSlotOne_measurable hf hB negative hH).add
    ((weightedSlotOne_measurable hf hB negative hH).comp (measurable_swap.prodMap measurable_id))

theorem weightedSlotOne_integral {f : X→UnitInterval} (hf : Measurable f)
    (ρ : Law) (hμ : Measure.map f P.toMeasure=ρ.toMeasure) (d : ℝ)
    {B : X→ℝ≥0∞} (hB : Measurable B) (negative : Bool) {H : UnitInterval→ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ p, weightedSlotOne f B negative H p
      ∂(childPairPrior P).toMeasure.prod ((physicalChildArmPrior P d).toMeasure.prod
        (physicalChildArmPrior P d).toMeasure)) =
      ∫⁻ x,B x * ennActualSignedStep ρ d negative H (f x) ∂P.toMeasure := by
  let C := PhysicalArmPacket X
  let A := (physicalChildArmPrior P d).toMeasure
  let M := P.toMeasure
  let G := weightedSlotOne f B negative H
  have hG := weightedSlotOne_measurable hf hB negative hH
  let F := fun t : X×(X×(C×C)) => G ((t.1,t.2.1),t.2.2)
  let e := MeasurableEquiv.prodAssoc (α:=X) (β:=X) (γ:=C×C)
  have hE : MeasurePreserving e ((M.prod M).prod (A.prod A)) (M.prod (M.prod (A.prod A))) :=
    measurePreserving_prodAssoc M M (A.prod A)
  have hF : Measurable F := hG.comp e.symm.measurable
  change (∫⁻ p,F (e p) ∂(M.prod M).prod (A.prod A))=_
  rw [hE.lintegral_comp hF,lintegral_prod F hF.aemeasurable]
  apply lintegral_congr
  intro x
  let m : X×(C×C)→UnitInterval×(UnitInterval×UnitInterval) :=
    Prod.map f (Prod.map (fieldArmRead f) (fieldArmRead f))
  have hm : Measurable m := hf.prodMap ((fieldArmRead_measurable hf).prodMap (fieldArmRead_measurable hf))
  let T : UnitInterval×(UnitInterval×UnitInterval)→ℝ≥0∞ := fun q => actualWeightedSlot negative H (f x) q
  have hT : Measurable T := actualWeightedSlot_at_measurable negative H hH (f x)
  change (∫⁻ z,B x*T (m z) ∂M.prod (A.prod A))=_
  have hInt : (∫⁻ z,T (m z) ∂M.prod (A.prod A)) = ennActualSignedStep ρ d negative H (f x) := by
    exact (lintegral_map (μ:=M.prod (A.prod A)) hT hm).symm.trans
      (congrArg (fun L => ∫⁻ z,T z ∂L) (physicalSiblingEnvironment_push P hf ρ hμ d))
  exact (lintegral_const_mul (μ:=M.prod (A.prod A)) (B x) (hT.comp hm)).trans
    (congrArg (fun v => B x*v) hInt)

theorem weighted_side_mark_budget {f : X→UnitInterval} (hf : Measurable f)
    (ρ : Law) (hμ : Measure.map f P.toMeasure=ρ.toMeasure) {d : ℝ} (hd : 0≤d)
    {B : X→ℝ≥0∞} (hB : Measurable B) (negative : Bool) {H : UnitInterval→ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ p,sideMarkedRead (weightedSlotBoth f B negative H) p
        ∂(physicalChildArmPrior P d).toMeasure.prod (physicalChildArmPrior P d).toMeasure) =
      2*ENNReal.ofReal d*(∫⁻ x,B x*ennActualSignedStep ρ d negative H (f x) ∂P.toMeasure) := by
  let C := PhysicalArmPacket X
  let A := (physicalChildArmPrior P d).toMeasure
  let M := P.toMeasure
  let L := (M.prod M).prod (A.prod A)
  let G := weightedSlotOne f B negative H
  let E : (X×X)×(C×C) → (X×X)×(C×C) := Prod.map Prod.swap id
  have hG := weightedSlotOne_measurable hf hB negative hH
  have hE : MeasurePreserving E L L :=
    (Measure.measurePreserving_swap (μ:=M) (ν:=M)).prod (MeasurePreserving.id _)
  rw [actual_side_mark_budget P hd _ (weightedSlotBoth_measurable hf hB negative hH)]
  change ENNReal.ofReal d*(∫⁻ p,G p+G (E p) ∂L)=_
  rw [lintegral_add_left hG, hE.lintegral_comp hG]
  change ENNReal.ofReal d*((∫⁻ p,weightedSlotOne f B negative H p ∂L)+
    (∫⁻ p,weightedSlotOne f B negative H p ∂L))=_
  rw [show (∫⁻ p,weightedSlotOne f B negative H p ∂L) =
      ∫⁻ x,B x*ennActualSignedStep ρ d negative H (f x) ∂P.toMeasure from
    weightedSlotOne_integral P hf ρ hμ d hB negative hH]
  rw [← two_mul,mul_left_comm,← mul_assoc]

#print axioms weightedSlotOne_integral
#print axioms weighted_side_mark_budget
end Response.SATModel.EnergyBridge
