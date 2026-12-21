module

public import Response.SAT.GRef
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Frame
open Green (Scene draw)
open ER (Law UnitInterval)
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

def branchAt (F : Scene X → ℝ) (z : Scene X) (x y : UnitInterval) :=
  F (z.1,(z.2.1.1,x),(z.2.2.1,y))

def redo (F : Scene X → ℝ) (z : Scene X) :=
  let step := fun y => (1-z.2.1.2.val)*branchAt F z End.off y +
      z.2.1.2.val*branchAt F z fullValue y
  (1-z.2.2.2.val)*step End.off + z.2.2.2.val*step fullValue

theorem reroll (ρ : Law) {F : Scene X → ℝ} (hF : Measurable F)
    (hi : Integrable F (draw μ (End.full ρ) (End.full ρ))) :
    Integrable (redo F) (draw μ (End.blind ρ) (End.blind ρ)) ∧
    (∫ z, redo F z ∂draw μ (End.blind ρ) (End.blind ρ)) =
      ∫ z, F z ∂draw μ (End.full ρ) (End.full ρ) := by
  have hh := Green.binary_split (End.full_cal ρ) (End.blind_cal ρ) (End.full_bit ρ)
  have a := (hh.left (End.full ρ).toMeasure).right μ
  have b := (hh.right (End.blind ρ).toMeasure).right μ
  obtain ⟨hl,he⟩ := a.pull hF hi
  have hw : Measurable (Green.pick _ _ _ F) :=
    ((measurable_const.sub a.mw).mul (hF.comp a.mf)).add (a.mw.mul (hF.comp a.mg))
  obtain ⟨hs,ht⟩ := b.pull hw hl
  exact ⟨hs,ht.trans he⟩

abbrev Twins (X : Type) := X × UnitInterval × UnitInterval
def siblings (μ : Measure X) (ρ : Law) := μ.prod (ρ.toMeasure.prod ρ.toMeasure)
def dup (z : Twins X) : Scene X :=
  (z.1,(z.2.2,z.2.2),(z.2.1,z.2.1))

theorem dup_law (μ : Measure X) [IsFiniteMeasure μ] (ρ : Law) :
    MeasurePreserving dup (siblings μ ρ) (draw μ (End.blind ρ) (End.blind ρ)) := by
  have hh : MeasurePreserving (fun x => (x,x)) ρ.toMeasure (End.blind ρ).toMeasure :=
    ⟨by fun_prop,rfl⟩
  exact (MeasurePreserving.id μ).prod ((hh.prod hh).comp Measure.measurePreserving_swap)

theorem twice (ρ : Law) {F : Scene X → ℝ} (hF : Measurable F)
    (hi : Integrable F (draw μ (End.full ρ) (End.full ρ))) :
    Integrable (fun z => redo F (dup z)) (siblings μ ρ) ∧
    (∫ z, redo F (dup z) ∂siblings μ ρ) =
      ∫ z, F z ∂draw μ (End.full ρ) (End.full ρ) := by
  have h := dup_law μ ρ
  have hm : Measurable (redo F) := by
    unfold redo branchAt
    fun_prop
  obtain ⟨hh,he⟩ := reroll ρ hF hi
  rw [← h.map_eq] at hh he
  rw [integral_map h.measurable.aemeasurable hm.aestronglyMeasurable] at he
  exact ⟨hh.comp_measurable h.measurable,he⟩
end Response.SAT.Frame