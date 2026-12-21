module

public import Response.SAT.Orient
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Green
open Reflection Observation

def stacked (p : State × State) : State :=
  (pairWith mult (p.1.1,pairWith mult p.2),p.1.2)

theorem stack_law (A B C D : ChannelLaw) :
    MeasurePreserving stacked ((coupled A B).prod (coupled C D))
      (coupled (merge A (merge C D)) B) := by
  let a := A.toMeasure
  let b := B.toMeasure
  let w := coupled C D
  have h₁ := measurePreserving_prodAssoc a b w
  have h₂ := (MeasurePreserving.id a).prod (Measure.measurePreserving_swap (μ := b) (ν := w))
  have h₃ := (measurePreserving_prodAssoc a w b).symm
  have h₄ (X Y : ChannelLaw) :
      MeasurePreserving (pairWith mult) (coupled X Y) (merge X Y).toMeasure :=
    ⟨(pair_cont mult_cont).measurable,rfl⟩
  have h₅ := (h₄ A (merge C D)).comp ((MeasurePreserving.id a).prod (h₄ C D))
  exact (h₅.prod (MeasurePreserving.id b)).comp (h₃.comp (h₂.comp h₁))

def gate (i : Bool) : State × State → State := if i then back else stacked
def leftArm (i : Bool) (A M N : ChannelLaw) := if i then merge A N else merge A (merge M N)
def rightArm (i : Bool) (A M : ChannelLaw) := if i then merge A M else A

theorem gate_law (i : Bool) (A M N : ChannelLaw) :
    MeasurePreserving (gate i) ((coupled A A).prod (coupled M N))
      (coupled (leftArm i A M N) (rightArm i A M)) := by
  cases i
  · exact stack_law A A M N
  exact cross_law A A M N

theorem bill_meas : Measurable bill := by unfold bill adjusted logCost lost after before; fun_prop

theorem gate_meas (i : Bool) : Measurable (fun z => bill (gate i z)) := by
  refine bill_meas.comp ?_
  cases i
  · change Measurable stacked
    unfold stacked pairWith mult
    fun_prop
  change Measurable back
  unfold back pairWith mult
  fun_prop

theorem gate_sum (i : Bool) (A M N : ChannelLaw) :
    (∫ z, bill (gate i z) ∂(coupled A A).prod (coupled M N)) =
      seriesFee (leftArm i A M N) (rightArm i A M) := by
  have h := gate_law i A M N
  rw [seriesFee,← h.map_eq,integral_map h.measurable.aemeasurable bill_meas.aestronglyMeasurable]

theorem gate_int (i : Bool) {A M N : ChannelLaw}
    {ρ σ : ER.Law} (ha : Calibrated ρ A) (hm : Calibrated σ M) (hn : Calibrated σ N)
    (hr : safe ρ) (hs : safe σ) :
    Integrable (fun z => bill (gate i z)) ((coupled A A).prod (coupled M N)) := by
  have h := gate_law i A M N
  refine (integrable_map_measure bill_meas.aestronglyMeasurable h.measurable.aemeasurable).mp ?_
  rw [h.map_eq]
  have hl : SafeArm (leftArm i A M N) := by
    cases i
    · exact merge_safe ha (hm.push hn mult_cont mult_affine) hr (hs.mult_push hs)
    exact merge_safe ha hn hr hs
  have hr : SafeArm (rightArm i A M) := by
    cases i
    · exact ha.safe hr
    exact merge_safe ha hm hr hs
  exact (fees_integrable hl hr).2.1
end Response.SAT.Green
