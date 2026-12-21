module

public import SATEnergyFixedWindowReadback
@[expose] public section

/-! The charge of any one child clause depends on the port's *true*
bare histories and two bits, not on a version at an artificial input.
Transfer this inequality in a form measurable on the full flag space. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

open ProbabilityTheory ReverseReport

def flagView (x : Cavity.Flag) : SignedLiteralStream :=
  ⟨fun n => (x.1,projectEntireEdgeReport x.2 n),fun _ _ _ => rfl⟩
theorem flagView_m : Measurable flagView :=
  (Measurable.of_eval fun n => measurable_fst.prodMk
    (((measurable_pi_apply n).comp projectEntireEdgeReport_measurable).comp measurable_snd)).subtype_mk

abbrev packLaw := halfFullKernel ∥ₖ halfFullKernel
def packRead (x : WholeClauseHalf × Letter) := rootWarning x.2.1 && rootWarning x.2.2
theorem packRead_m : Measurable packRead :=
  (measurable_of_finite (fun x : Bool × Bool=> x.1 && x.2)).comp
    ((rootWarning_measurable.comp (measurable_fst.comp measurable_snd)).prodMk
      (rootWarning_measurable.comp (measurable_snd.comp measurable_snd)))
def packCost (t : Cyl) (s b : Bool) (x : WholeClauseHalf × Letter) :=
  ∫ z,testPair t (s,b,z.1,
    (graft (false,false,x.1.1,x.2.1) z.2.1).2.2,
    (graft (false,false,x.1.2,x.2.2) z.2.2).2.2) ∂pairSeed
theorem packCost_m (t : Cyl) (s b : Bool) : Measurable (packCost t s b) := by
  let F := fun z : (WholeClauseHalf × Letter) × PairSeed => (s,b,z.2.1,
    (graft (false,false,z.1.1.1,z.1.2.1) z.2.2.1).2.2,
    (graft (false,false,z.1.1.2,z.1.2.2) z.2.2.2).2.2)
  have hF : Measurable F := by unfold F graft; fun_prop
  exact ((testPair_m t).comp hF).stronglyMeasurable.integral_prod_right'.measurable
def packMean (t : Cyl) (s b : Bool) :=
  parameterizedReadMean packLaw packRead (packCost t s b)
def charge (t : Cyl) (s : Bool) (x : Cavity.Flag) :=
  packMean t s x.2.2.1 (x.2.1.2,x.2.2.2)
private theorem packMean_pair_m (t : Cyl) (s : Bool) :
    Measurable (fun x : (WholeClauseHalf × Bool) × Bool => packMean t s x.2 x.1) := by
  apply measurable_from_prod_countable_left
  intro b
  exact parameterizedReadMean_measurable packLaw packRead_m (packCost_m t s b)

private def chargeArgs (x : Cavity.Flag) : (WholeClauseHalf × Bool) × Bool :=
  ((x.2.1.2, x.2.2.2), x.2.2.1)

private theorem chargeArgs_m : Measurable chargeArgs := by
  exact ((measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd))

theorem charge_m (t : Cyl) (s : Bool) : Measurable (charge t s) := by
  change Measurable ((fun x : (WholeClauseHalf × Bool) × Bool => packMean t s x.2 x.1) ∘ chargeArgs)
  exact (packMean_pair_m t s).comp chargeArgs_m

theorem charge_eq (t : Cyl) (s : Bool) (x : Cavity.Flag) :
    charge t s x =
      ∫ u,packCost t s x.2.2.1 (x.2.1.2,u)
        ∂cond ((halfFullKernel x.2.1.2.1).prod (halfFullKernel x.2.1.2.2))
          (clauseBitEvent x.2.2.2) := by
  unfold charge packMean parameterizedReadMean packLaw
  rw [finiteReadMean_eq_integral_cond,Kernel.parallelComp_apply]
  rfl

theorem charge_billed {t : Cyl} {g : UnitProbe} (h : Billed (askC t) g) (s : Bool) :
    ∀ᵐ w ∂rootedClauseWarningLaw, charge t s (Cavity.flag (w,s)) ≤
      (g (flagView (Cavity.flag (w,s)))).val := by
  filter_upwards [askC_front t,h s] with w hw he
  rw [charge_eq]
  exact (hw s).symm.le.trans he

theorem charge_in (t : Cyl) (s b : Bool) (x : Cavity.Flag) (p : WholeHalf) (r : MarkedPath)
    (c : PhysicalClauseIndex p) (he : x.2.1.2=row p c) (h₁ : x.2.2.1=b)
    (h₂ : x.2.2.2=pulses p r c) :
    (∫ u,childValue t s b p c u ∂fibreV p r c) = charge t s x := by
  rw [charge_eq,he,h₁,h₂]
  rfl

#print axioms charge_in
#print axioms charge_billed
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
