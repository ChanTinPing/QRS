module

public import SATEnergyFixedWindowRate
@[expose] public section

/-! Single-slot incoming label marginals before observing root bits. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

open ReverseReport ReverseReport.Cavity

variable {d : ℕ}

def vShape (d : ℕ) (p : WholeHalf) : ((i : Fin (d+1)) → BareShape i.val) :=
  fun i => readBareShape i.val (p i.val)

def cShape (d : ℕ) (p : WholeClauseHalf) : CLabel d :=
  fun i => (readBareShape i.val (p.1 i.val),readBareShape i.val (p.2 i.val))

theorem vShape_m (d : ℕ) : Measurable (vShape d) :=
  Measurable.of_eval (fun i => (readBareShape_measurable i.val).comp (measurable_pi_apply i.val))

theorem cShape_m (d : ℕ) : Measurable (cShape d) :=
  Measurable.of_eval (fun i =>
    ((readBareShape_measurable i.val).comp ((measurable_pi_apply i.val).comp measurable_fst)).prodMk
      ((readBareShape_measurable i.val).comp ((measurable_pi_apply i.val).comp measurable_snd)))

theorem incomingC (a : CLabel d) :
    tagMass (d:=d) true a = wholeChildPrior.toMeasure {z | cShape d z = a} := by
  have hm : MeasurableSet {z | cShape d z = a} := (cShape_m d) (measurableSet_singleton _)
  have he : MeasurableSet {j | tag (d:=d) true j = a} := Set.to_countable _ |>.measurableSet
  let T := (univ : Set WholeHalf) ×ˢ {z | cShape d z = a}
  have ht : MeasurableSet T := MeasurableSet.univ.prod hm
  rw [tagMass,signedActualEdgeLaw,Measure.map_apply (signedActualEdgeReport_measurable d) he]
  have hh : signedActualEdgeReport d ⁻¹' {j | tag (d:=d) true j = a} =
      (Prod.fst ⁻¹' T) ×ˢ (univ : Set Bool) := by
    ext z
    change cShape d z.1.1.2 = a ↔ (_ ∧ cShape d z.1.1.2 = a) ∧ _
    simp
  rw [hh,Measure.prod_prod,measure_univ,mul_one,← Measure.map_apply measurable_fst ht,
    rootedClauseBare_preserved]
  unfold T clauseBareLaw
  rw [Measure.prod_prod,measure_univ,one_mul]
  rfl

theorem incomingV (a : VLabel d) :
    tagMass (d:=d) false a = wholeBareLaw {z | vShape d z = a.2} *
      probeMeasure fairBitLaw {a.1} := by
  have hm : MeasurableSet {z | vShape d z = a.2} := (vShape_m d) (measurableSet_singleton _)
  have he : MeasurableSet {j | tag (d:=d) false j = a} := Set.to_countable _ |>.measurableSet
  let T := {z | vShape d z = a.2} ×ˢ (univ : Set WholeClauseHalf)
  have ht : MeasurableSet T := hm.prod MeasurableSet.univ
  rw [tagMass,signedActualEdgeLaw,Measure.map_apply (signedActualEdgeReport_measurable d) he]
  have hh : signedActualEdgeReport d ⁻¹' {j | tag (d:=d) false j = a} =
      (Prod.fst ⁻¹' T) ×ˢ {a.1} := by
    ext z
    change (z.2,vShape d z.1.1.1) = a ↔ (vShape d z.1.1.1 = a.2 ∧ _) ∧ z.2 = a.1
    simp [Prod.ext_iff,and_comm]
  rw [hh,Measure.prod_prod,← Measure.map_apply measurable_fst ht,rootedClauseBare_preserved]
  unfold T clauseBareLaw
  rw [Measure.prod_prod,measure_univ,mul_one]

#print axioms incomingC
#print axioms incomingV
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
