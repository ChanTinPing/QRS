module

public import TrueFourCycleIndependentOffFreshActualWalkVertices
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators Matrix
noncomputable section

def offFreshRepeatTags (m : ℕ) : Finset (Fin (m+1)×Fin (m+1)) :=
  Finset.univ.filter (fun q=>q.1.val<q.2.val ∧ ¬(q.1.val=0 ∧ q.2.val=m))

def offFreshInteriorTags (m : ℕ) : Finset (Fin (m+1)) :=
  Finset.univ.filter (fun j=>0<j.val ∧ j.val<m)

def offFreshSimpleEndpointRoster {I : Type*} [Fintype I]
    (A : I→I→Prop) (m : ℕ) (x y : I) (F : Finset I) : Finset (OffFreshWalkCode I m) :=
  (offFreshWalkClosedRoster A m x y).filter fun w=>
    (∀ q∈offFreshRepeatTags m,offFreshWalkVertex m x w q.2≠offFreshWalkVertex m x w q.1) ∧
    (∀ j∈offFreshInteriorTags m,offFreshWalkVertex m x w j∉F)

/-- Exactly cover the rejected walks by native repeated-at-(i,j)
or banned-at-i atom masks. The permitted start/end equality is
excluded from the mask roster even when the endpoints coincide. -/
theorem off_fresh_endpoint_mask_cover {I : Type*} [Fintype I]
    (A : I→I→Prop) (m : ℕ) (x y : I) (F : Finset I) :
    let all := offFreshWalkClosedRoster A m x y
    let good := offFreshSimpleEndpointRoster A m x y F
    let rep (q : Fin (m+1)×Fin (m+1)) := all.filter fun w=>
      offFreshWalkVertex m x w q.2=offFreshWalkVertex m x w q.1
    let ban (q : Fin (m+1)×I) := all.filter fun w=>offFreshWalkVertex m x w q.1=q.2
    all\good⊆(offFreshRepeatTags m).biUnion rep∪
      ((offFreshInteriorTags m)×ˢF).biUnion ban := by
  intro all good rep ban w hw
  obtain ⟨hAll,hBad⟩ := Finset.mem_sdiff.mp hw
  by_cases hRep : ∀ q∈offFreshRepeatTags m,offFreshWalkVertex m x w q.2≠offFreshWalkVertex m x w q.1
  · have hBan : ¬∀ j∈offFreshInteriorTags m,offFreshWalkVertex m x w j∉F := by
      intro h
      exact hBad (Finset.mem_filter.mpr ⟨hAll,hRep,h⟩)
    push Not at hBan
    obtain ⟨j,hj,hHit⟩ := hBan
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨(j,offFreshWalkVertex m x w j),Finset.mem_product.mpr ⟨hj,hHit⟩,
        Finset.mem_filter.mpr ⟨hAll,rfl⟩⟩)
  · push Not at hRep
    obtain ⟨q,hq,hHit⟩ := hRep
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_filter.mpr ⟨hAll,hHit⟩⟩)

theorem off_fresh_repeat_tags_card (m : ℕ) :
    (offFreshRepeatTags m).card≤(m+1)^2 := by
  refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
  simp [Fintype.card_prod,pow_two]

theorem off_fresh_ban_tags_card {I : Type*} (m : ℕ) (F : Finset I) :
    ((offFreshInteriorTags m)×ˢF).card≤(m+1)*F.card := by
  rw [Finset.card_product]
  apply Nat.mul_le_mul_right
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)

#print axioms off_fresh_endpoint_mask_cover
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
