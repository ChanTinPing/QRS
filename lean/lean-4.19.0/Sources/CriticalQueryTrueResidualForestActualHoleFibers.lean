module

public import CriticalQueryTrueResidualCommonHole
public import CriticalQueryTrueResidualForestChordCard
public import CriticalQueryTrueResidualForestChordReroot
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {P Q X : Type*} [Fintype P] [Fintype Q] [DecidableEq X]

/-- Exact physical embedding of a prescribed graph into a specified host
roster, including all absent pairs. -/
def ForestExactAssign (H : Finset X) (G : SimpleGraph X) (S : SimpleGraph P) (f : P→X) : Prop :=
  (∀ i,f i∈H) ∧ Function.Injective f ∧ ∀ i j,G.Adj (f i) (f j) ↔ S.Adj i j

/-- Once the exterior assignment is fixed and both candidate states
have no cross edges, their fiber sizes are counts in the same *closed*
hole, rather than in two separately conditioned residual hosts. -/
def forest_common_hole_fiber_equiv (R : Finset X) (G : SimpleGraph X) [DecidableRel G.Adj]
    (S : SimpleGraph (P⊕Q)) (A : SimpleGraph P) (B : SimpleGraph Q)
    (hA : ∀ i j, S.Adj (.inl i) (.inl j) ↔ A.Adj i j)
    (hB : ∀ i j, S.Adj (.inr i) (.inr j) ↔ B.Adj i j)
    (hNo : ∀ i j, ¬S.Adj (.inl i) (.inr j))
    (e : Q→X) (he : ForestExactAssign R G B e) :
    { f : P⊕Q→X // ForestExactAssign R G S f ∧ ∀ j,f (.inr j)=e j } ≃
    { g : P→X // ForestExactAssign (residualClosedHole G R (univ.image e)) G A g } where
  toFun f := ⟨fun i=>f.val (.inl i),by
    refine ⟨?_,fun i j h=>Sum.inl.inj (f.property.1.2.1 h),?_⟩
    · intro i
      rw [mem_residualClosedHole_iff]
      refine ⟨f.property.1.1 _,?_,?_⟩
      · intro hh
        obtain ⟨j,_,hj⟩ := mem_image.mp hh
        have hh' : f.val (.inr j)=f.val (.inl i) := (f.property.2 j).trans hj
        exact Sum.inr_ne_inl (f.property.1.2.1 hh')
      · intro x hx hh
        obtain ⟨j,_,hj⟩ := mem_image.mp hx
        rw [←hj,←f.property.2 j] at hh
        exact hNo i j ((f.property.1.2.2 _ _).mp hh)
    · intro i j
      exact (f.property.1.2.2 _ _).trans (hA i j)⟩
  invFun g := ⟨Sum.elim g.val e,by
    refine ⟨⟨?_,?_,?_⟩,fun _=>rfl⟩
    · rintro (i|j)
      · exact (mem_residualClosedHole_iff G R _ _ |>.mp (g.property.1 i)).1
      · exact he.1 j
    · rintro (i|j) (i'|j') hh
      · exact congrArg Sum.inl (g.property.2.1 hh)
      · have h := (mem_residualClosedHole_iff G R _ _ |>.mp (g.property.1 i)).2.1
        change g.val i=e j' at hh
        exact False.elim (h (hh.symm ▸ mem_image_of_mem e (mem_univ j')))
      · have h := (mem_residualClosedHole_iff G R _ _ |>.mp (g.property.1 i')).2.1
        change e j=g.val i' at hh
        exact False.elim (h (hh ▸ mem_image_of_mem e (mem_univ j)))
      · exact congrArg Sum.inr (he.2.1 hh)
    · rintro (i|j) (i'|j')
      · exact (g.property.2.2 i i').trans (hA i i').symm
      · refine iff_of_false ?_ (hNo i j')
        exact (mem_residualClosedHole_iff G R _ _ |>.mp (g.property.1 i)).2.2 _ (mem_image_of_mem e (mem_univ j'))
      · refine iff_of_false ?_ (fun hh=>hNo i' j hh.symm)
        exact fun hh=>(mem_residualClosedHole_iff G R _ _ |>.mp (g.property.1 i')).2.2 _ (mem_image_of_mem e (mem_univ j)) hh.symm
      · exact (he.2.2 j j').trans (hB j j').symm⟩
  left_inv f := Subtype.ext (funext (fun i=>by cases i with
    | inl i => rfl
    | inr j => exact (f.property.2 j).symm))
  right_inv g := Subtype.ext (funext (fun _=>rfl))

/-- The exact adjacency-and-injection signature used in a common hole is
the same counted set as the recursive induced forest roster. -/
def forest_exact_assign_labeling_equiv (H : Finset X) (G : SimpleGraph X) (t : ForestShape) :
    { f : ForestPosition t→X // ForestExactAssign H G (forestShapeGraph t) f } ≃
    { a // a ∈ (forestLabelings H G t none).filter (fun a=>¬forestBad G t none ∅ a) } := by
  classical
  let C := forest_labeling_positions_equiv (X:=X) t
  have hf (a : ForestLabeling X t) : C a=forestPosLabel t a :=
    funext (forest_labeling_positions_apply t a)
  refine C.symm.subtypeEquiv ?_
  intro f
  let a := C.symm f
  have hMap : f=forestPosLabel t a := by rw [←hf a,C.apply_symm_apply]
  change ForestExactAssign H G (forestShapeGraph t) f ↔
    a ∈ (forestLabelings H G t none).filter (fun a=>¬forestBad G t none ∅ a)
  -- Rewrite only the occurrence of f in the embedding predicate.
  conv_lhs => rw [hMap]
  rw [mem_filter]
  constructor
  · rintro ⟨hr,hi,hA⟩
    have hl := (forest_hom_labeling_position_iff H G t none a).mpr
      ⟨hr,fun i j hj=>(hA i j).mpr hj,fun _ _=>trivial⟩
    exact ⟨hl,forest_induced_no_bad G t none ∅ a hi hA
      (fun _=>not_mem_empty _) (fun i z hz=>False.elim (not_mem_empty _ hz))⟩
  · rintro ⟨hl,hn⟩
    exact ⟨(forest_hom_labeling_position_iff H G t none a).mp hl |>.1,
      forest_good_label_injective H G t none ∅ a hl hn,
      forest_good_label_adjacency H G t none ∅ a hl hn trivial⟩

theorem forest_exact_assign_card (H : Finset X) (G : SimpleGraph X) (t : ForestShape) :
    (Nat.card { f : ForestPosition t→X // ForestExactAssign H G (forestShapeGraph t) f }:ℝ)=
      forestInducedCount H G t none ∅ := by
  classical
  rw [Nat.card_congr (forest_exact_assign_labeling_equiv H G t),Nat.card_eq_fintype_card,Fintype.card_coe]
  rfl

theorem forest_actual_exterior_count_eq_induced (R : Finset X) (G : SimpleGraph X) [DecidableRel G.Adj]
    (t : ForestShape) (S : SimpleGraph (ForestPosition t⊕Q)) (B : SimpleGraph Q)
    (hA : ∀ i j, S.Adj (.inl i) (.inl j) ↔ (forestShapeGraph t).Adj i j)
    (hB : ∀ i j, S.Adj (.inr i) (.inr j) ↔ B.Adj i j)
    (hNo : ∀ i j, ¬S.Adj (.inl i) (.inr j))
    (e : Q→X) (he : ForestExactAssign R G B e) :
    (Nat.card { f : ForestPosition t⊕Q→X // ForestExactAssign R G S f ∧
      ∀ j,f (.inr j)=e j }:ℝ) =
      forestInducedCount (residualClosedHole G R (univ.image e)) G t none ∅ := by
  rw [Nat.card_congr (forest_common_hole_fiber_equiv R G S (forestShapeGraph t) B hA hB hNo e he)]
  exact forest_exact_assign_card _ _ _

end
end JSP960.CriticalQuery.FixedSample

