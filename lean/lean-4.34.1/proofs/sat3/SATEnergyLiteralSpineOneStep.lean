module

public import SATEnergyWeightedArmMark
@[expose] public section

/-! One literal Poisson mark keeps the complete marked child and
replaces only the three off-path reads by their exact independent
environment. This is the transport needed for a fixed-leaf-value spine;
the marked child's scalar value is not read here at all. -/
set_option maxHeartbeats 500000
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Set Response.ER Response.SAT
namespace Response.SATModel.EnergyBridge

abbrev SlotEnvironment := UnitInterval×(UnitInterval×UnitInterval)

variable {X : Type} [MeasurableSpace X] (P : ProbabilityMeasure X)

def oneLiteralSlotRead (f : X→UnitInterval) (G : X×SlotEnvironment→ℝ≥0∞)
    (p : (X×X)×(PhysicalArmPacket X×PhysicalArmPacket X)) : ℝ≥0∞ :=
  G (p.1.1,f p.1.2,fieldArmRead f p.2.1,fieldArmRead f p.2.2)

theorem oneLiteralSlotRead_measurable {f : X→UnitInterval} (hf : Measurable f)
    {G : X×SlotEnvironment→ℝ≥0∞} (hG : Measurable G) :
    Measurable (oneLiteralSlotRead f G) := by
  let R := (X×X)×(PhysicalArmPacket X×PhysicalArmPacket X)
  have h₁ : Measurable (fun p : R => p.1.1) := measurable_fst.fst
  have h₂ : Measurable (fun p : R => f p.1.2) := hf.comp measurable_fst.snd
  have ha : Measurable (fun p : R => fieldArmRead f p.2.1) := (fieldArmRead_measurable hf).comp measurable_snd.fst
  have hb : Measurable (fun p : R => fieldArmRead f p.2.2) := (fieldArmRead_measurable hf).comp measurable_snd.snd
  exact hG.comp (h₁.prodMk (h₂.prodMk (ha.prodMk hb)))

def bothLiteralSlotReads (f : X→UnitInterval) (G : X×SlotEnvironment→ℝ≥0∞)
    (p : (X×X)×(PhysicalArmPacket X×PhysicalArmPacket X)) : ℝ≥0∞ :=
  oneLiteralSlotRead f G p+oneLiteralSlotRead f G (p.1.swap,p.2)

theorem bothLiteralSlotReads_measurable {f : X→UnitInterval} (hf : Measurable f)
    {G : X×SlotEnvironment→ℝ≥0∞} (hG : Measurable G) :
    Measurable (bothLiteralSlotReads f G) :=
  (oneLiteralSlotRead_measurable hf hG).add
    ((oneLiteralSlotRead_measurable hf hG).comp (measurable_swap.prodMap measurable_id))

theorem literal_slot_source_integral {f : X→UnitInterval} (hf : Measurable f) (ρ : Law)
    (hμ : Measure.map f P.toMeasure=ρ.toMeasure) (d : ℝ)
    {G : X×SlotEnvironment→ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ p,oneLiteralSlotRead f G p
      ∂(childPairPrior P).toMeasure.prod ((physicalChildArmPrior P d).toMeasure.prod
        (physicalChildArmPrior P d).toMeasure)) =
    ∫⁻ p,G p ∂P.toMeasure.prod (slopeSiblingLaw ρ d) := by
  let C := PhysicalArmPacket X
  let A := (physicalChildArmPrior P d).toMeasure
  let M := P.toMeasure
  let e := MeasurableEquiv.prodAssoc (α:=X) (β:=X) (γ:=C×C)
  let m := Prod.map f (Prod.map (fieldArmRead f) (fieldArmRead f))
  have hm : Measurable m := hf.prodMap ((fieldArmRead_measurable hf).prodMap (fieldArmRead_measurable hf))
  have hE : MeasurePreserving e ((M.prod M).prod (A.prod A)) (M.prod (M.prod (A.prod A))) :=
    measurePreserving_prodAssoc M M (A.prod A)
  have hR : Measurable (Prod.map (id : X→X) m) := measurable_id.prodMap hm
  have hF : Measurable (G ∘ Prod.map (id : X→X) m) := hG.comp hR
  change (∫⁻ p,(G ∘ Prod.map (id : X→X) m) (e p) ∂(M.prod M).prod (A.prod A))=_
  rw [hE.lintegral_comp hF]
  have hmap : Measure.map (Prod.map (id : X→X) m) (M.prod (M.prod (A.prod A))) =
      M.prod (slopeSiblingLaw ρ d) := by
    rw [← Measure.map_prod_map _ _ measurable_id hm,Measure.map_id,
      show Measure.map m (M.prod (A.prod A)) = slopeSiblingLaw ρ d from
        physicalSiblingEnvironment_push P hf ρ hμ d]
  exact (lintegral_map (μ:=M.prod (M.prod (A.prod A))) hG hR).symm.trans
    (congrArg (fun μ => ∫⁻ p,G p ∂μ) hmap)

theorem actual_letter_independent_mark {f : X→UnitInterval} (hf : Measurable f) (ρ : Law)
    (hμ : Measure.map f P.toMeasure=ρ.toMeasure) {d : ℝ} (hd : 0≤d)
    {G : X×SlotEnvironment→ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ p,sideMarkedRead (bothLiteralSlotReads f G) p
      ∂(physicalChildArmPrior P d).toMeasure.prod (physicalChildArmPrior P d).toMeasure) =
    2*ENNReal.ofReal d*(∫⁻ p,G p ∂P.toMeasure.prod (slopeSiblingLaw ρ d)) := by
  let C := PhysicalArmPacket X
  let A := (physicalChildArmPrior P d).toMeasure
  let M := P.toMeasure
  let L := (M.prod M).prod (A.prod A)
  let E : (X×X)×(C×C)→(X×X)×(C×C) := Prod.map Prod.swap id
  let Z := oneLiteralSlotRead f G
  have hZ := oneLiteralSlotRead_measurable hf hG
  have hE : MeasurePreserving E L L :=
    (Measure.measurePreserving_swap (μ:=M) (ν:=M)).prod (MeasurePreserving.id _)
  rw [actual_side_mark_budget P hd _ (bothLiteralSlotReads_measurable hf hG)]
  change ENNReal.ofReal d*(∫⁻ p,Z p+Z (E p) ∂L)=_
  rw [lintegral_add_left hZ,hE.lintegral_comp hZ]
  have he : (∫⁻ p,Z p ∂L)=∫⁻ p,G p ∂P.toMeasure.prod (slopeSiblingLaw ρ d) :=
    literal_slot_source_integral P hf ρ hμ d hG
  rw [he,← two_mul,mul_left_comm,← mul_assoc]

#print axioms literal_slot_source_integral
#print axioms actual_letter_independent_mark
end Response.SATModel.EnergyBridge
