module

public import SATEnergyActualMeasuredClock
public import SATEnergyThreeProductRegroup
@[expose] public section

/-!
# Partition all physical local clock labels into the three endpoint arrays

Before clause selection these are independent full arrays. Clausal
selection acts on the hard marks, not on these labels. The order can
be permuted, so the same law can be used for any tested side pair.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Response.ER
namespace Response.SATModel.EnergyBridge

section Array
variable {J A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]

theorem splitFinThreeArrays (π : Equiv.Perm (Fin 3)) :
    MeasurePreserving
      (fun y : Fin 3 × J → A => ((fun j => y (π 0,j)),(fun j => y (π 1,j)),fun j => y (π 2,j)))
      (Measure.infinitePi (fun _ : Fin 3 × J => μ))
      ((Measure.infinitePi (fun _ : J => μ)).prod
        ((Measure.infinitePi (fun _ : J => μ)).prod (Measure.infinitePi (fun _ : J => μ)))) := by
  let ν := Measure.infinitePi (fun _ : J => μ)
  let e := MeasurableEquiv.curry (Fin 3) J A
  have he : MeasurePreserving e.symm (Measure.infinitePi (fun _ : Fin 3 => ν))
      (Measure.infinitePi (fun _ : Fin 3 × J => μ)) :=
    ⟨e.symm.measurable,Measure.infinitePi_map_curry_symm _⟩
  let reord := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => J → A) π.symm
  have hr : MeasurePreserving reord (Measure.infinitePi (fun _ : Fin 3 => ν))
      (Measure.infinitePi (fun _ : Fin 3 => ν)) :=
    ⟨reord.measurable,Measure.infinitePi_map_piCongrLeft (fun _ : Fin 3 => ν) π.symm⟩
  have hc := (measurePreserving_piTriple ν).comp (hr.comp he.symm)
  have hR (f : Fin 3 → J → A) (i : Fin 3) : reord f i = f (π i) := by
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 3 => J → A) π.symm f (π i)
    rw [Equiv.symm_apply_apply] at h
    exact h
  convert hc using 1
  funext y
  change (_,_,_) = (reord (e y) 0,reord (e y) 1,reord (e y) 2)
  rw [hR,hR,hR]
  rfl
end Array

def clockLabelsAt (Z : ClockSiteLabels) (i : Fin 3) : HalfClockLabels :=
  ((fun l t => Z.1 (i,l) t),fun l => Z.2 (i,l))

def tripleClockLabels (π : Equiv.Perm (Fin 3)) (Z : ClockSiteLabels) :
    HalfClockLabels × HalfClockLabels × HalfClockLabels :=
  (clockLabelsAt Z (π 0),clockLabelsAt Z (π 1),clockLabelsAt Z (π 2))

theorem tripleClockLabels_law (δ : UnitInterval) (π : Equiv.Perm (Fin 3)) :
    MeasurePreserving (tripleClockLabels π) (actualClockLabelLaw δ)
      ((isolatedLabelLaw δ).prod ((isolatedLabelLaw δ).prod (isolatedLabelLaw δ))) := by
  exact (measurePreserving_exchange3 : MeasurePreserving _
    _ ((isolatedLabelLaw δ).prod ((isolatedLabelLaw δ).prod (isolatedLabelLaw δ)))).comp
    (measurePreserving_pair (splitFinThreeArrays (temporalSiteLabels δ) π)
      (splitFinThreeArrays (probeMeasure fairBitLaw) π))

#print axioms splitFinThreeArrays
#print axioms tripleClockLabels_law
end Response.SATModel.EnergyBridge
