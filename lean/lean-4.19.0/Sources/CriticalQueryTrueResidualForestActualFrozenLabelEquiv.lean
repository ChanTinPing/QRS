module

public import CriticalQueryTrueResidualForestActualEditOriginalHole
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {X P Q : Type*} [DecidableEq X] [Fintype Q]

/-- Restrict a full labeling with a fixed frozen block and no cross
edges. This is a measure-preserving reindexing for any uniform law on
that fiber: it introduces no extra weight for the kept rest shape. -/
def forest_frozen_labeling_equiv
    (R : Finset X) (G : SimpleGraph X) [DecidableRel G.Adj]
    (e : Q→X) (heR : ∀ q,e q∈R) (he : Function.Injective e) (keep : SimpleGraph P→Prop) :
    { f : P⊕Q→X // (∀ i,f i∈R) ∧ Function.Injective f ∧
      (∀ q,f (.inr q)=e q) ∧
      (∀ p q,¬G.Adj (f (.inl p)) (f (.inr q))) ∧
      keep (G.comap (f ∘ Sum.inl)) } ≃
    ForestPhysicalRetained (residualClosedHole G R (univ.image e)) G keep where
  toFun f := ⟨f.val ∘ Sum.inl,by
    refine ⟨?_,f.property.2.1.comp Sum.inl_injective,f.property.2.2.2.2⟩
    intro p
    refine (mem_residualClosedHole_iff G R (univ.image e) (f.val (.inl p))).mpr ⟨f.property.1 _,?_,?_⟩
    · rintro h
      obtain ⟨q,_,hq⟩:=mem_image.mp h
      exact Sum.inr_ne_inl (f.property.2.1 ((f.property.2.2.1 q).trans hq))
    · intro x hx hA
      obtain ⟨q,_,rfl⟩:=mem_image.mp hx
      exact f.property.2.2.2.1 p q ((f.property.2.2.1 q).symm ▸ hA)⟩
  invFun f := ⟨Sum.elim f.val e,by
    refine ⟨?_,?_,fun _=>rfl,?_,f.property.2.2⟩
    · rintro (p|q)
      · exact ((mem_residualClosedHole_iff G R _ _).mp (f.property.1 p)).1
      · exact heR q
    · rintro (p|q) (p'|q') hh
      · exact congrArg Sum.inl (f.property.2.1 hh)
      · have h := ((mem_residualClosedHole_iff G R _ _).mp (f.property.1 p)).2.1
        change f.val p=e q' at hh
        exact (h (hh.symm ▸ mem_image_of_mem e (mem_univ q'))).elim
      · have h := ((mem_residualClosedHole_iff G R _ _).mp (f.property.1 p')).2.1
        change e q=f.val p' at hh
        exact (h (hh ▸ mem_image_of_mem e (mem_univ q))).elim
      · exact congrArg Sum.inr (he hh)
    · intro p q
      exact ((mem_residualClosedHole_iff G R _ _).mp (f.property.1 p)).2.2 _ (mem_image_of_mem e (mem_univ q))⟩
  left_inv f := Subtype.ext (funext (fun i=>by cases i with
    | inl i=>rfl
    | inr j=>exact (f.property.2.2.1 j).symm))
  right_inv f := Subtype.ext rfl

end
end JSP960.CriticalQuery.Predictable

