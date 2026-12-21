module

public import SATEnergyLiteralFullSpine
@[expose] public section

/-! Order reversal for the finite iid marked-spine measure. This is
only a relabelling, including for the unnormalized signed-slot measure. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory
namespace Response.SATModel.EnergyBridge
open Response.SATModel

def literalSpineSnoc : (n : ℕ) → LiteralOuterSpine n×SignedSlotEnvironment → LiteralOuterSpine (n+1)
  | 0,p => (p.2,())
  | n+1,p => (p.1.1,literalSpineSnoc n (p.1.2,p.2))

theorem literalSpineSnoc_preserves (n : ℕ) :
    MeasurePreserving (literalSpineSnoc n)
      ((literalOuterSpineLaw n).prod (physicalSignedEnvironmentLaw Boundary.prior Boundary.rate))
      (literalOuterSpineLaw (n+1)) := by
  let E := SignedSlotEnvironment
  let ν := physicalSignedEnvironmentLaw Boundary.prior Boundary.rate
  induction n with
  | zero =>
    let f := fun p : Unit×E => (p.2,())
    change MeasurePreserving f ((Measure.dirac ()).prod ν) (ν.prod (Measure.dirac ()))
    have hm : Measurable f := measurable_snd.prodMk measurable_const
    refine ⟨hm,?_⟩
    rw [Measure.dirac_prod,Measure.prod_dirac,Measure.map_map hm measurable_prodMk_left]
    rfl
  | succ n ih =>
    let A := literalOuterSpineLaw n
    let e := MeasurableEquiv.prodAssoc (α:=E) (β:=LiteralOuterSpine n) (γ:=E)
    have he : MeasurePreserving e ((ν.prod A).prod ν) (ν.prod (A.prod ν)) :=
      measurePreserving_prodAssoc ν A ν
    have hf : MeasurePreserving (Prod.map (id : E→E) (literalSpineSnoc n))
        (ν.prod (A.prod ν)) (ν.prod (literalOuterSpineLaw (n+1))) :=
      (MeasurePreserving.id ν).prod ih
    exact hf.comp he

def literalSpineReverse : (n : ℕ) → LiteralOuterSpine n → LiteralOuterSpine n
  | 0,p => p
  | n+1,p => literalSpineSnoc n (literalSpineReverse n p.2,p.1)

theorem literalSpineReverse_preserves (n : ℕ) :
    MeasurePreserving (literalSpineReverse n) (literalOuterSpineLaw n) (literalOuterSpineLaw n) := by
  induction n with
  | zero => exact MeasurePreserving.id _
  | succ n ih =>
    let ν := physicalSignedEnvironmentLaw Boundary.prior Boundary.rate
    let A := literalOuterSpineLaw n
    have hs : MeasurePreserving (Prod.swap : SignedSlotEnvironment×LiteralOuterSpine n→_)
        (ν.prod A) (A.prod ν) := Measure.measurePreserving_swap
    have hi : MeasurePreserving (Prod.map (literalSpineReverse n) id) (A.prod ν) (A.prod ν) :=
      ih.prod (MeasurePreserving.id ν)
    exact (literalSpineSnoc_preserves n).comp (hi.comp hs)

theorem actual_full_spine_read_reversed (n : ℕ) {G : Response.ER.UnitInterval×LiteralOuterSpine n→ℝ≥0∞}
    (hG : Measurable G) :
    (∫⁻ w,literalSpineRead n (fun q => G (q.1,literalSpineReverse n q.2)) w ∂(bareWindowLaw n).toMeasure) =
      ∫⁻ q,G q ∂Boundary.prior.toMeasure.prod (literalOuterSpineLaw n) := by
  let P := Boundary.prior.toMeasure
  let A := literalOuterSpineLaw n
  let e := Prod.map (id : Response.ER.UnitInterval→Response.ER.UnitInterval) (literalSpineReverse n)
  have hE : MeasurePreserving e (P.prod A) (P.prod A) :=
    (MeasurePreserving.id P).prod (literalSpineReverse_preserves n)
  have hF : Measurable (G ∘ e) := hG.comp hE.measurable
  change (∫⁻ w,literalSpineRead n (G ∘ e) w ∂(bareWindowLaw n).toMeasure)=_
  rw [actual_full_spine_read n hF]
  exact hE.lintegral_comp hG

#print axioms literalSpineReverse_preserves
#print axioms actual_full_spine_read_reversed
end Response.SATModel.EnergyBridge
