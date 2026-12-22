module

public import BookPrivateCavitySameMStaticTrueDegreeGateOffPathProbability
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset
open scoped ENNReal BigOperators Classical
noncomputable section

def degreeGateCoordinateGroup {I J X : Type*} (g : I→J) :
    (I→X) ≃ ((j : J)→{i // g i=j}→X) where
  toFun x j i := x i.1
  invFun y i := y (g i) ⟨i,rfl⟩
  left_inv _ := rfl
  right_inv y := by
    funext j i
    rcases i with ⟨i,hi⟩
    subst j
    rfl

def degreeGateCoordinateGroupMeasurable {I J X : Type*} [MeasurableSpace X] (g : I→J) :
    (I→X) ≃ᵐ ((j : J)→{i // g i=j}→X) where
  toEquiv := degreeGateCoordinateGroup g
  measurable_toFun := Measurable.of_eval (fun _=>Measurable.of_eval (fun i=>measurable_pi_apply i.1))
  measurable_invFun := Measurable.of_eval (fun i=>(measurable_pi_apply (⟨i,rfl⟩ : {q // g q=g i})).comp (measurable_pi_apply (g i)))

/-- Exact grouping of independent finite clock coordinates into
disjoint path, used-core, and off-path subtree blocks. This is a
measure push-forward, so it can regroup nonidentical clock laws. -/
theorem degree_gate_measure_group_coordinates {I J X : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] (g : I→J) (μ : I→Measure X) [∀ i,IsProbabilityMeasure (μ i)] :
    let ν (j : J) := Measure.pi (fun i : {i // g i=j}=>μ i.1)
    MeasurePreserving (degreeGateCoordinateGroupMeasurable g)
      (Measure.pi μ) (Measure.pi ν) := by
  intro ν
  let E := degreeGateCoordinateGroupMeasurable (X:=X) g
  have hRev : MeasurePreserving E.symm (Measure.pi ν) (Measure.pi μ) := by
    refine ⟨E.symm.measurable,?_⟩
    apply (Measure.pi_eq (fun s hs=>?_)).symm
    rw [Measure.map_apply E.symm.measurable
      (MeasurableSet.pi (Set.to_countable (Set.univ : Set I)) (fun i _=>hs i))]
    have hPre : E.symm ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun j=>Set.univ.pi (fun i : {i // g i=j}=>s i.1)) := by
      ext x
      simp only [Set.mem_preimage,Set.mem_univ_pi]
      change (∀ i,E.symm x i∈s i) ↔ ∀ j,∀ i : {i // g i=j},x j i∈s i.1
      constructor
      · intro H j i
        obtain ⟨i,hi⟩ := i
        subst j
        change E.symm x i ∈ s i
        exact H i
      · intro H i
        change x (g i) ⟨i,rfl⟩ ∈ s i
        exact H (g i) ⟨i,rfl⟩
    rw [hPre,Measure.pi_pi]
    change (∏ j,ν j (Set.univ.pi fun i : {i // g i=j}=>s i.1))=_
    simp_rw [ν,Measure.pi_pi]
    rw [←Fintype.prod_sigma (f:=fun z : (Σ j : J,{i // g i=j})=>μ z.2.1 (s z.2.1))]
    let f : (Σ j : J,{i // g i=j}) ≃ I := Equiv.sigmaFiberEquiv g
    exact Fintype.prod_equiv f (fun z=>μ z.2.1 (s z.2.1)) (fun z=>μ z (s z)) (fun _=>rfl)
  exact hRev.symm E.symm

end
end JSP960.BookPrivateCavity
