module

public import SATEnergyActualPoissonLayerAE
public import SATEnergyThreeProductRegroup
@[expose] public section

/-!
# All three physical bare environments are valid together at a marked slot

On each actual finite Poisson layer, the full environment, the same
list with its one marked slot removed, and either marked child can be
tested with the relevant almost-sure full-tree assertion. There is no
need to choose versions pointwise on the exceptional null sets.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter
namespace Response.SATModel.EnergyBridge

theorem fixedPhysicalLayer_ae' {P : WholeHalf → Prop}
    (h : ∀ᵐ p ∂wholeBareLaw,P p) (k : ℕ) :
    ∀ᵐ x ∂(piReport wholeChildPrior.toMeasure k).prod wholeStarArm.toMeasure,P (reconstructBareOpp k x) := by
  have hm : QuasiMeasurePreserving (reconstructBareOpp k)
    ((piReport wholeChildPrior.toMeasure k).prod wholeStarArm.toMeasure) wholeBareLaw :=
    ⟨(reconstructBareOpp_measurable k).aemeasurable,genuineLayer_absoluteContinuous k⟩
  exact QuasiMeasurePreserving.ae hm h

section Slot
variable {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]

theorem piReport_chosenSlot {n : ℕ} (j : Fin (n+1)) :
    MeasurePreserving (fun f : Fin (n+1) → A => (f j,Fin.removeNth j f))
      (piReport μ (n+1)) (μ.prod (piReport μ n)) :=
  measurePreserving_piFinSuccAbove (fun _ => μ) j

theorem piReport_reindex {n : ℕ} (π : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun f : Fin n → A => f ∘ π) (piReport μ n) (piReport μ n) := by
  let g := MeasurableEquiv.piCongrLeft (fun _ : Fin n => A) π.symm
  have h : (fun f : Fin n → A => f ∘ π) = g := by
    funext f i
    have he := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => A) π.symm f (π i)
    rw [Equiv.symm_apply_apply] at he
    change f (π i) = g f i
    exact he.symm
  rw [h]
  exact measurePreserving_piCongrLeft (fun _ => μ) π.symm

end Slot

theorem fixedPhysicalOffLayer_ae {P : WholeHalf → Prop}
    (h : ∀ᵐ p ∂wholeBareLaw,P p) {n : ℕ} (j : Fin (n+1)) :
    ∀ᵐ x ∂(piReport wholeChildPrior.toMeasure (n+1)).prod wholeStarArm.toMeasure,
      P (reconstructBareOpp n (Fin.removeNth j x.1,x.2)) := by
  have hm : MeasurePreserving (fun f : Fin (n+1) → WholeClauseHalf => Fin.removeNth j f)
      (piReport wholeChildPrior.toMeasure (n+1)) (piReport wholeChildPrior.toMeasure n) := by
    let ν := wholeChildPrior.toMeasure
    let q := piReport ν n
    have hS : MeasurePreserving Prod.snd (ν.prod q) q := by
      exact ⟨measurable_snd,Measure.snd_prod⟩
    exact hS.comp (piReport_chosenSlot ν j)
  exact (measurePreserving_pair hm (MeasurePreserving.id wholeStarArm.toMeasure)).quasiMeasurePreserving.ae
    (fixedPhysicalLayer_ae' h n)

theorem fixedPhysicalReorderedLayer_ae {P : WholeHalf → Prop}
    (h : ∀ᵐ p ∂wholeBareLaw,P p) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∀ᵐ x ∂(piReport wholeChildPrior.toMeasure n).prod wholeStarArm.toMeasure,
      P (reconstructBareOpp n (x.1 ∘ π,x.2)) :=
  (measurePreserving_pair (piReport_reindex wholeChildPrior.toMeasure π)
    (MeasurePreserving.id wholeStarArm.toMeasure)).quasiMeasurePreserving.ae (fixedPhysicalLayer_ae' h n)

theorem fixedPhysicalChosenChild_ae {P : WholeHalf → Prop}
    (h : ∀ᵐ p ∂wholeBareLaw,P p) {n : ℕ} (j : Fin (n+1)) :
    ∀ᵐ x ∂(piReport wholeChildPrior.toMeasure (n+1)).prod wholeStarArm.toMeasure,
      P (x.1 j).1 ∧ P (x.1 j).2 := by
  have hν : ∀ᵐ e ∂wholeChildPrior.toMeasure,P e.1 ∧ P e.2 :=
    (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)
  exact Measure.quasiMeasurePreserving_fst.ae
    ((measurePreserving_eval (μ := fun _ : Fin (n+1) => wholeChildPrior.toMeasure) j).quasiMeasurePreserving.ae hν)

#print axioms fixedPhysicalOffLayer_ae
#print axioms fixedPhysicalReorderedLayer_ae
#print axioms fixedPhysicalChosenChild_ae
end Response.SATModel.EnergyBridge
