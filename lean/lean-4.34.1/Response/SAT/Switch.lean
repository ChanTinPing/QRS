module

public import Response.SAT.Random
public import Response.SAT.Insert
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Reflection
open Observation
variable {A B C D : ChannelLaw}

theorem sound (ha : SafeArm A) (hb : SafeArm B) : Sound (coupled A B) :=
  ⟨(Measure.quasiMeasurePreserving_fst.ae ha.1).and
    (Measure.quasiMeasurePreserving_snd.ae hb.1),
    ha.2.comp_fst B.toMeasure,hb.2.comp_snd A.toMeasure⟩

def back (p : State × State) : State :=
  (pairWith mult (p.1.1,p.2.2),pairWith mult (p.1.2,p.2.1))

theorem cross_law (A B C D : ChannelLaw) :
    MeasurePreserving back ((coupled A B).prod (coupled C D))
      (coupled (merge A D) (merge B C)) := by
  let a := A.toMeasure
  let b := B.toMeasure
  let c := C.toMeasure
  let d := D.toMeasure
  have h₁ := measurePreserving_prodAssoc a b (c.prod d)
  have h₂ := (MeasurePreserving.id a).prod
    ((MeasurePreserving.id b).prod (Measure.measurePreserving_swap (μ := c) (ν := d)))
  have h₃ := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc b d c).symm
  have h₄ := (MeasurePreserving.id a).prod
    ((Measure.measurePreserving_swap (μ := b) (ν := d)).prod (MeasurePreserving.id c))
  have h₅ := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc d b c)
  have h₆ := (measurePreserving_prodAssoc a d (b.prod c)).symm
  have h₇ (X Y : ChannelLaw) :
      MeasurePreserving (pairWith mult) (coupled X Y) (merge X Y).toMeasure :=
    ⟨(pair_cont mult_cont).measurable,rfl⟩
  exact ((h₇ A D).prod (h₇ B C)).comp
    (h₆.comp (h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))))

def expanded (x y : State) := (logCost (post x y)+ (1-post x y))/prior x y

theorem bill_back (p : State × State) : bill (back p) = expanded p.1 p.2 := by
  have hx (a b c d : ℝ) : (1-a*d)*(1-b*c) = 1-total a b c d := by
    unfold total; ring
  simp only [expanded,bill,adjusted,post,prior,back,lost,after,before,pairWith,mult,hx,sub_sub_cancel]

theorem expanded_meas : Measurable (fun p : State × State => expanded p.1 p.2) := by
  unfold expanded post prior total logCost
  fun_prop

theorem merged_bill (A B C D : ChannelLaw) :
    (∫ p : State × State, expanded p.1 p.2 ∂(coupled A B).prod (coupled C D)) =
      seriesFee (merge A D) (merge B C) := by
  have hm : Measurable bill := by unfold bill adjusted logCost lost after before; fun_prop
  rw [seriesFee,← (cross_law A B C D).map_eq,
    integral_map (cross_law A B C D).measurable.aemeasurable hm.aestronglyMeasurable]
  simp only [bill_back]
end Response.SAT.Reflection
