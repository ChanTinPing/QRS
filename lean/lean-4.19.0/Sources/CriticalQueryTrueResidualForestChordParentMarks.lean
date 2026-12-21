module

public import CriticalQueryTrueResidualForestChordJointFullIntegral
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def forestChordEndpointSet (t : ForestShape)
    (F : Finset (ForestPosition t×ForestPosition t)) : Finset (ForestPosition t) :=
  F.image Prod.fst ∪ F.image Prod.snd

def forestChordParentSet (t : ForestShape)
    (F : Finset (ForestPosition t×ForestPosition t)) : Finset (ForestPosition t) :=
  let E := forestChordEndpointSet t F
  E ∪ E.biUnion (fun i=>(forestPosParent t i).toList.toFinset)

omit [Fintype X] [DecidableEq X] in
theorem forest_chord_parent_set_card (t : ForestShape)
    (F : Finset (ForestPosition t×ForestPosition t)) :
    (forestChordParentSet t F).card≤4*F.card := by
  classical
  let E := forestChordEndpointSet t F
  have hE : E.card≤2*F.card := by
    exact (card_union_le _ _).trans (by
      rw [two_mul]
      exact Nat.add_le_add card_image_le card_image_le)
  have hP : (E.biUnion (fun i=>(forestPosParent t i).toList.toFinset)).card≤E.card := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ i∈E,(1:ℕ) := sum_le_sum (by
        intro i hi
        cases hp : forestPosParent t i <;> simp [hp])
      _ = _ := by simp
  change (E ∪ E.biUnion (fun i=>(forestPosParent t i).toList.toFinset)).card≤4*F.card
  exact (card_union_le _ _).trans (by omega)

def forestPhysicalParentClean (G : SimpleGraph X) (t : ForestShape)
    (f : ForestPosition t→X) (i j : ForestPosition t) : Prop :=
  forestLaterClean G ((forestPosParent t j).map f) (f i) (f j) ∧
  forestLaterClean G ((forestPosParent t i).map f) (f j) (f i)

def forestParentCleanJointTest (G : SimpleGraph X) (t : ForestShape)
    (F : Finset (ForestPosition t×ForestPosition t)) (f : ForestPosition t→X) : ℝ :=
  if ∀ ij∈F,forestPhysicalParentClean G t f ij.1 ij.2 then 1 else 0

omit [Fintype X] [DecidableEq X] in
theorem forest_parent_clean_support (G : SimpleGraph X) (t : ForestShape)
    (F : Finset (ForestPosition t×ForestPosition t)) (f g : ForestPosition t→X)
    (h : ∀ i∈forestChordParentSet t F,f i=g i) :
    forestParentCleanJointTest G t F f=forestParentCleanJointTest G t F g := by
  classical
  unfold forestParentCleanJointTest
  congr 1
  apply propext
  apply forall_congr'
  intro ij
  apply imp_congr_right
  intro hij
  have hI : ij.1∈forestChordEndpointSet t F := mem_union_left _ (mem_image_of_mem _ hij)
  have hJ : ij.2∈forestChordEndpointSet t F := mem_union_right _ (mem_image_of_mem _ hij)
  have hP (i : ForestPosition t) (hi : i∈forestChordEndpointSet t F) :
      (forestPosParent t i).map f=(forestPosParent t i).map g := by
    cases hp : forestPosParent t i with
    | none => rfl
    | some j =>
      have hj : j∈forestChordParentSet t F := mem_union_right _
        (mem_biUnion.mpr ⟨i,hi,by simp [hp]⟩)
      simp [h j hj]
  rw [forestPhysicalParentClean,forestPhysicalParentClean,hP _ hI,hP _ hJ,
    h _ (mem_union_left _ hI),h _ (mem_union_left _ hJ)]

omit [Fintype X] [DecidableEq X] in
theorem forest_clean_implies_parent_clean (G : SimpleGraph X) (t : ForestShape)
    (g : ForestPosition t→X) (i j : ForestPosition t)
    (h : forestCleanChord G t ((forest_labeling_positions_equiv t).symm g) i j) :
    forestPhysicalParentClean G t g i j := by
  let a := (forest_labeling_positions_equiv t).symm g
  have hEq (j : ForestPosition t) : forestPosLabel t a j=g j := by
    rw [←forest_labeling_positions_apply]
    exact congrFun ((forest_labeling_positions_equiv t).apply_symm_apply g) j
  have hPar (b : ForestPosition t) : forestPosParentLabel t a none b=((forestPosParent t b).map g) := by
    unfold forestPosParentLabel
    cases hB : forestPosParent t b <;> simp [hEq]
  have h1 := forest_clean_chord_later_parent G t a i j h
  have h2 := forest_clean_chord_later_parent G t a j i ((forest_clean_chord_symm G t a i j).mp h)
  rw [hPar,hEq,hEq] at h1 h2
  exact ⟨h1,h2⟩
end
end JSP960.CriticalQuery.FixedSample
