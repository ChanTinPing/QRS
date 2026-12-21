module

public import Response.SAT.GRef
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Frame
open Green (Scene draw samples)
open Reflection

section
variable {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W]

def weave (p : (X × Y) × (Z × W)) := ((p.1.1,p.2.1),(p.1.2,p.2.2))

theorem weave_law (x : Measure X) (y : Measure Y) (z : Measure Z) (w : Measure W)
    [SFinite x] [SFinite y] [SFinite z] [SFinite w] :
    MeasurePreserving weave ((x.prod y).prod (z.prod w)) ((x.prod z).prod (y.prod w)) := by
  have he := (measurePreserving_prodAssoc z y w).comp
    ((Measure.measurePreserving_swap (μ := y) (ν := z)).prod (MeasurePreserving.id w))
  have hh := he.comp (measurePreserving_prodAssoc y z w).symm
  exact (measurePreserving_prodAssoc x z (y.prod w)).symm.comp
    (((MeasurePreserving.id x).prod hh).comp (measurePreserving_prodAssoc x y (z.prod w)))
end

abbrev Batch := (Node × Node) × State
def gather (ν A : ChannelLaw) := ((cloud ν).prod (cloud ν)).prod (coupled A A)
instance (ν A : ChannelLaw) : IsProbabilityMeasure (gather ν A) := by
  unfold gather coupled
  infer_instance

def mark (z : Scene Batch) : Scene State × (ℝ × ℝ) :=
  ((z.1.2,pairWith avoid (z.2.1,z.1.1.1.1),pairWith avoid (z.2.2,z.1.1.2.1)),
    (z.1.1.1.2,z.1.1.2.2))

theorem mark_law (ν A M : ChannelLaw) :
    MeasurePreserving mark (draw (gather ν A) M M)
      ((draw (coupled A A) (hit M ν) (hit M ν)).prod samples) := by
  let a := coupled A A
  let r := line.prod line
  let n := coupled ν ν
  let m := coupled M M
  have : IsFiniteMeasure n := by unfold n coupled; infer_instance
  have : IsFiniteMeasure m := by unfold m coupled; infer_instance
  have : IsFiniteMeasure r := by unfold r; infer_instance
  have : IsFiniteMeasure a := by unfold a coupled; infer_instance
  have hj : MeasurePreserving (pairWith avoid) (coupled M ν) (hit M ν).toMeasure :=
    ⟨(pair_cont avoid_cont).measurable,rfl⟩
  have hp := (hj.prod hj).comp (weave_law M.toMeasure M.toMeasure ν.toMeasure ν.toMeasure)
  have h₁ := (Measure.measurePreserving_swap (μ := n.prod r) (ν := a)).comp
    ((weave_law ν.toMeasure line ν.toMeasure line).prod (MeasurePreserving.id a))
  have h₂ := (measurePreserving_prodAssoc a (n.prod r) m).comp (h₁.prod (MeasurePreserving.id m))
  have h₃ := ((measurePreserving_prodAssoc m n r).symm.comp
    (Measure.measurePreserving_swap (μ := n.prod r) (ν := m)))
  have h₄ := (measurePreserving_prodAssoc a (m.prod n) r).symm.comp
    (((MeasurePreserving.id a).prod h₃).comp h₂)
  exact (((MeasurePreserving.id a).prod hp).prod (MeasurePreserving.id r)).comp h₄

end Response.SAT.Frame