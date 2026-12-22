module

public import BookPrivateCavitySameMStaticTrueDegreeGateCoordinatePartition
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter
open scoped ENNReal BigOperators Classical
noncomputable section

/-- Condition mathematically only on the selected positive clock
coordinates. All off-path cubes are disjoint and their prescribed
incoming horizons may depend arbitrarily (measurably) on those clocks. -/
theorem degree_gate_path_off_blocks_fubini {X J : Type*} {Y : J→Type*}
    [Fintype J] [MeasurableSpace X] [∀ j,MeasurableSpace (Y j)]
    (μ : Measure X) (ν : ∀ j,Measure (Y j)) [∀ j,IsProbabilityMeasure (ν j)]
    (A : Set X) (hA : MeasurableSet A) (B : ∀ j,Set (X×Y j))
    (hB : ∀ j,MeasurableSet (B j)) :
    (μ.prod (Measure.pi ν)) {z : X×(∀ j,Y j) | z.1∈A ∧ ∀ j,(z.1,z.2 j)∈B j} =
      ∫⁻ x in A, ∏ j,ν j (Prod.mk x ⁻¹' B j) ∂μ := by
  let F : Set (X×(∀ j,Y j)) := {z | z.1∈A ∧ ∀ j,(z.1,z.2 j)∈B j}
  have hF : MeasurableSet F := by
    change MeasurableSet ({z : X×(∀ j,Y j) | z.1∈A} ∩ {z : X×(∀ j,Y j) | ∀ j,(z.1,z.2 j)∈B j})
    apply (hA.preimage measurable_fst).inter
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun j=>(hB j).preimage
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))
  rw [Measure.prod_apply hF,←lintegral_indicator hA]
  apply lintegral_congr
  intro x
  by_cases hx : x∈A
  · rw [indicator_of_mem hx]
    have hSect : Prod.mk x ⁻¹' F = Set.univ.pi (fun j=>Prod.mk x ⁻¹' B j) := by
      ext z
      simp [F,hx]
    rw [hSect,Measure.pi_pi]
  · rw [indicator_of_notMem hx]
    have hSect : Prod.mk x ⁻¹' F=∅ := by ext z; simp [F,hx]
    simp [hSect]

end
end JSP960.BookPrivateCavity
