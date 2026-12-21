module

public import SATEnergyLiteralSpineOneStep
@[expose] public section

/-! A complete signed step of the literal deleted-slot spine. The only
weights are the two physical child positions and the Poisson rate. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Response.ER Response.SAT
namespace Response.SATModel.EnergyBridge

abbrev SignedSlotEnvironment := Bool×SlotEnvironment

variable {X : Type} [MeasurableSpace X] (P : ProbabilityMeasure X)

def literalSignedSlotRead (f : X→UnitInterval) (G : X×SignedSlotEnvironment→ℝ≥0∞)
    (p : PhysicalArmPacket X×PhysicalArmPacket X) : ℝ≥0∞ :=
  sideMarkedRead (bothLiteralSlotReads f (fun q => G (q.1,false,q.2))) p +
  sideMarkedRead (bothLiteralSlotReads f (fun q => G (q.1,true,q.2))) p.swap

def physicalSignedEnvironmentLaw (ρ : Law) (d : ℝ) : Measure SignedSlotEnvironment :=
  (2 * ENNReal.ofReal d) • ((Measure.dirac false + Measure.dirac true).prod (slopeSiblingLaw ρ d))

theorem literalSignedSlotRead_measurable {f : X→UnitInterval} (hf : Measurable f)
    {G : X×SignedSlotEnvironment→ℝ≥0∞} (hG : Measurable G) :
    Measurable (literalSignedSlotRead f G) := by
  let U := X×SlotEnvironment
  let F (b : Bool) := fun q : U => G (q.1,b,q.2)
  have hF (b : Bool) : Measurable (F b) :=
    hG.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hS (b : Bool) := sideMarkedRead_measurable _ (bothLiteralSlotReads_measurable hf (hF b))
  exact (hS false).add ((hS true).comp measurable_swap)

theorem physical_signed_spine_step {f : X→UnitInterval} (hf : Measurable f) (ρ : Law)
    (hμ : Measure.map f P.toMeasure=ρ.toMeasure) {d : ℝ} (hd : 0≤d)
    {G : X×SignedSlotEnvironment→ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ p,literalSignedSlotRead f G p
      ∂(physicalChildArmPrior P d).toMeasure.prod (physicalChildArmPrior P d).toMeasure) =
    ∫⁻ p,G p ∂P.toMeasure.prod (physicalSignedEnvironmentLaw ρ d) := by
  let U := X×SlotEnvironment
  let A := (physicalChildArmPrior P d).toMeasure
  let E := slopeSiblingLaw ρ d
  let μ := P.toMeasure
  let F (b : Bool) := fun q : U => G (q.1,b,q.2)
  have hF (b : Bool) : Measurable (F b) :=
    hG.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hS (b : Bool) := sideMarkedRead_measurable _ (bothLiteralSlotReads_measurable hf (hF b))
  change (∫⁻ p,sideMarkedRead (bothLiteralSlotReads f (F false)) p +
    sideMarkedRead (bothLiteralSlotReads f (F true)) p.swap ∂A.prod A)=_
  rw [lintegral_add_left (hS false),
    (Measure.measurePreserving_swap (μ:=A) (ν:=A)).lintegral_comp (hS true)]
  rw [actual_letter_independent_mark P hf ρ hμ hd (hF false),actual_letter_independent_mark P hf ρ hμ hd (hF true)]
  let z := 2*ENNReal.ofReal d
  let ν := (Measure.dirac false + Measure.dirac true).prod E
  have hν : IsFiniteMeasure ν := by
    unfold ν
    infer_instance
  change z*(∫⁻ p,F false p ∂μ.prod E)+z*(∫⁻ p,F true p ∂μ.prod E)=∫⁻ p,G p ∂μ.prod (z • ν)
  rw [Measure.prod_smul_right,lintegral_smul_measure,smul_eq_mul,← mul_add]
  congr 1
  change (∫⁻ p,F false p ∂μ.prod E)+(∫⁻ p,F true p ∂μ.prod E)=∫⁻ p,G p ∂μ.prod ν
  rw [lintegral_prod _ (hF false).aemeasurable,lintegral_prod _ (hF true).aemeasurable,
    lintegral_prod _ hG.aemeasurable]
  let g (b : Bool) := fun x : X => ∫⁻ e,G (x,b,e) ∂E
  have hg (b : Bool) : Measurable (g b) := (hF b).lintegral_prod_right'
  change (∫⁻ x,g false x ∂μ)+(∫⁻ x,g true x ∂μ)=∫⁻ x,∫⁻ a,G (x,a) ∂ν ∂μ
  apply (lintegral_add_left (μ:=μ) (hg false) (g true)).symm.trans
  apply lintegral_congr
  intro x
  have h : Measurable (fun a : SignedSlotEnvironment => G (x,a)) :=
    hG.comp measurable_prodMk_left
  change g false x+g true x =
    ∫⁻ a,G (x,a) ∂(Measure.dirac false + Measure.dirac true).prod E
  rw [lintegral_prod _ h.aemeasurable,lintegral_add_measure,
    lintegral_dirac' _ (h.lintegral_prod_right' (ν:=E)),
    lintegral_dirac' _ (h.lintegral_prod_right' (ν:=E))]

#print axioms literalSignedSlotRead_measurable
#print axioms physical_signed_spine_step
end Response.SATModel.EnergyBridge
