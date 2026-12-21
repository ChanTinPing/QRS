module

public import Response.ERLower.QRSColourSelectorMark
@[expose] public section

open scoped Classical BigOperators
open MeasureTheory Finset
noncomputable section
namespace Response.ERLower.QRSColour

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
  [SecondCountableTopology T]

theorem selected_physical_port (μ ν : ProbabilityMeasure T) {n : ℕ}
    (F : C(Fin (n+1) → T,ℝ)) (s : Fin (n+1)) (b : Bool) :
    continuousCondRead μ ν F (@Fin.insertNth n (fun _ => Bool) s b (fun _ => false)) =
      ∫ y, (∫ x,F (@Fin.insertNth n (fun _ => T) s x y) ∂(twoLaws μ ν b).toMeasure)
        ∂Measure.pi (fun _ : Fin n => μ.toMeasure) := by
  let z := @Fin.insertNth n (fun _ => Bool) s b (fun _ => false)
  let M (i : Fin (n+1)) := (twoLaws μ ν (z i)).toMeasure
  letI : ∀ i, SigmaFinite (M i) := fun i => inferInstanceAs (SigmaFinite (twoLaws μ ν (z i)).toMeasure)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => T) s
  have hP := (measurePreserving_piFinSuccAbove M s).symm
  have hm : M s=(twoLaws μ ν b).toMeasure := by simp [M,z]
  have hy : (fun i : Fin n => M (s.succAbove i))=fun _ => μ.toMeasure := by
    funext i
    simp [M,z,twoLaws]
  have H : Integrable F (Measure.pi M) :=
    F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have H2 : Integrable (fun q : T × (Fin n → T)=>F (e.symm q))
      ((M s).prod (Measure.pi (fun i => M (s.succAbove i)))) :=
    (hP.integrable_comp_emb e.symm.measurableEmbedding).mpr H
  change (∫ x,F x ∂Measure.pi M)=_
  rw [← hP.integral_comp' F]
  rw [integral_prod_symm _ H2,hm,hy]
  simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]

theorem selected_false_port (μ ν : ProbabilityMeasure T) {n : ℕ}
    (F : C(Fin (n+1) → T,ℝ)) (s : Fin (n+1)) :
    continuousCondRead μ ν F (fun _ => false) =
      ∫ y, (∫ x,F (@Fin.insertNth n (fun _ => T) s x y) ∂μ.toMeasure)
        ∂Measure.pi (fun _ : Fin n => μ.toMeasure) := by
  have h : (@Fin.insertNth n (fun _ => Bool) s false (fun _ => false))=(fun _ => false) := by
    ext i
    refine Fin.succAboveCases s ?_ ?_ i
    · simp
    · intro j; simp
  simpa only [h,twoLaws,Bool.false_eq_true,if_false] using selected_physical_port μ ν F s false

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.selected_physical_port