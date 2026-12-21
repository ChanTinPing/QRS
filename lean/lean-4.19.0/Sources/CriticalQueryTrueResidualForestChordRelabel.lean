module

public import CriticalQueryTrueResidualForestChordActualEndpoint
public import CriticalQueryTrueResidualForestChordFullFactor
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*}

/-- Any test on the entire typed tuple, including many marked coordinates,
is preserved by a shape isomorphism. -/
theorem forest_hom_relabel_event (H : Finset X) (G : SimpleGraph X)
    (t s : ForestShape) (E : ForestPosition t ≃ ForestPosition s)
    (hE : ∀ i j, forestPosAdj t i j ↔ forestPosAdj s (E i) (E j))
    (test : (ForestPosition t→X)→Prop) :
    ((forestLabelings H G t none).filter (fun a=>test (forestPosLabel t a))).card =
    ((forestLabelings H G s none).filter (fun a=>test (fun j=>forestPosLabel s a (E j)))).card := by
  classical
  let C := forest_labeling_positions_equiv (X:=X) t
  let D := forest_labeling_positions_equiv (X:=X) s
  let T (a : ForestLabeling X t) : ForestLabeling X s := D.symm (fun j=>C a (E.symm j))
  let S (b : ForestLabeling X s) : ForestLabeling X t := C.symm (fun i=>D b (E i))
  have hT : ∀ a j,forestPosLabel s (T a) j=forestPosLabel t a (E.symm j) := by
    intro a j
    rw [←forest_labeling_positions_apply,←forest_labeling_positions_apply]
    exact congrFun (D.apply_symm_apply _) j
  have hS : ∀ b j,forestPosLabel t (S b) j=forestPosLabel s b (E j) := by
    intro b j
    rw [←forest_labeling_positions_apply,←forest_labeling_positions_apply]
    exact congrFun (C.apply_symm_apply _) j
  have hTS : ∀ b,T (S b)=b := by
    intro b
    apply D.injective
    funext j
    change forest_labeling_positions_equiv s (T (S b)) j=forest_labeling_positions_equiv s b j
    simp only [forest_labeling_positions_apply,hT,hS,Equiv.apply_symm_apply]
  have hST : ∀ a,S (T a)=a := by
    intro a
    apply C.injective
    funext j
    change forest_labeling_positions_equiv t (S (T a)) j=forest_labeling_positions_equiv t a j
    simp only [forest_labeling_positions_apply,hT,hS,Equiv.symm_apply_apply]
  apply card_bij (fun a _=>T a)
  · intro a ha
    obtain ⟨hm,he⟩ := mem_filter.mp ha
    obtain ⟨hu,hg,_⟩ := (forest_hom_labeling_position_iff H G t none a).mp hm
    apply mem_filter.mpr
    refine ⟨(forest_hom_labeling_position_iff H G s none (T a)).mpr ⟨?_,?_,fun _ _=>trivial⟩,?_⟩
    · intro j
      rw [hT]
      exact hu _
    · intro j k h
      simp only [hT]
      apply hg
      apply (hE _ _).mpr
      simpa only [Equiv.apply_symm_apply] using h
    · simpa only [hT,Equiv.symm_apply_apply] using he
  · intro a _ b _ h
    simpa only [hST] using congrArg S h
  · intro b hb
    obtain ⟨hm,he⟩ := mem_filter.mp hb
    obtain ⟨hu,hg,_⟩ := (forest_hom_labeling_position_iff H G s none b).mp hm
    refine ⟨S b,mem_filter.mpr ⟨(forest_hom_labeling_position_iff H G t none (S b)).mpr
      ⟨?_,?_,fun _ _=>trivial⟩,?_⟩,hTS b⟩
    · intro j
      rw [hS]
      exact hu _
    · intro j k h
      simp only [hS]
      exact hg _ _ ((hE j k).mp h)
    · rw [show forestPosLabel t (S b)=(fun j=>forestPosLabel s b (E j)) from funext (hS b)]
      exact he

end
end JSP960.CriticalQuery.FixedSample

