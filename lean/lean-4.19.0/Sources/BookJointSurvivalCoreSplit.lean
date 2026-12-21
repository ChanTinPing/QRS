module

public import BookJointSurvivalOrderedPacket
@[expose] public section

/-! Separating selected physical clocks from all remaining coordinates is
a measure-preserving product split, even for a certificate whose clocks
are an arbitrary injective embedding of the host types. -/

namespace JSP960.BookJointSurvival
open MeasureTheory Set
open scoped ENNReal

variable {I A : Type*} [Fintype I] [Fintype A]

noncomputable def freeIndices (key : A ↪ I) :=
  {i : I // i ∉ Set.range key}

noncomputable instance instFintypeFreeIndices (key : A ↪ I) : Fintype (freeIndices key) := by
  classical
  unfold freeIndices
  infer_instance

noncomputable def splitClocks (key : A ↪ I) (x : I → ℝ) :
    (A → ℝ) × (freeIndices key → ℝ) :=
  ((fun a => x (key a)),(fun i => x i.val))

theorem split_independent_core_clocks (μ : Measure ℝ) [IsProbabilityMeasure μ] (key : A ↪ I) :
    MeasurePreserving (splitClocks key) (PriorityClockLaw.clockMeasure μ)
      ((PriorityClockLaw.clockMeasure μ : Measure (A → ℝ)).prod
        (PriorityClockLaw.clockMeasure μ : Measure (freeIndices key → ℝ))) := by
  classical
  let S := {i : I // i ∈ Set.range key}
  let : Fintype S := Subtype.fintype _
  let f := Equiv.ofInjective (⇑key) key.injective
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => ℝ) (fun i => i ∈ Set.range key)
  let c := MeasurableEquiv.piCongrLeft (fun _ : A => ℝ) f.symm
  have hSplit := measurePreserving_piEquivPiSubtypeProd (fun _ : I => μ) (fun i => i ∈ Set.range key)
  have hC := measurePreserving_piCongrLeft (fun _ : A => μ) f.symm
  have hRest : MeasurePreserving (fun x : freeIndices key → ℝ => x)
      (Measure.pi (fun _ : freeIndices key => μ)) (Measure.pi (fun _ : freeIndices key => μ)) :=
    MeasurePreserving.id _
  have hP := (hC.prod hRest).comp hSplit
  unfold PriorityClockLaw.clockMeasure
  convert hP using 1
  funext x
  ext a
  · change x (key a) = (Equiv.piCongrLeft (fun _ : A => ℝ) f.symm) (fun i => x i.val) a
    have he := Equiv.piCongrLeft_apply_apply (fun _ : A => ℝ) f.symm (fun i => x i.val) (f a)
    rw [Equiv.symm_apply_apply] at he
    exact he.symm
  · rfl

end JSP960.BookJointSurvival
