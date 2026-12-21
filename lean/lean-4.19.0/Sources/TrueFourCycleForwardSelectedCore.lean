module

public import TrueFourCycleForwardForkGeometry
public import BookJointSurvivalRetainedScaffold
public import TrueFourCycleForwardNativeRoot
@[expose] public section

/-! The natural forward scaffold retains both spokes of each named
birth. Unlike a reverse path cut, it is closed under the actual parent
map before defining outside branches. Thus every retained child of a
named forward root is itself a named job, and its time is later. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer}

theorem selected_core_contains_born {m : ℕ} (L : BirthLog m) (S : Finset (Fin m))
    (i : Fin m) (hi : i∈S) (b : Bool) : L.bornEdge i b∈L.seed∪L.selectedBirthResources S := by
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(i,b),Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩,rfl⟩)

theorem born_in_selected_core_iff {m : ℕ} (L : BirthLog m) (S : Finset (Fin m))
    (i : Fin m) (b : Bool) :
    L.bornEdge i b∈L.seed∪L.selectedBirthResources S ↔ i∈S := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h|h
    · exact (L.bornEdge_not_seed i b h).elim
    · obtain ⟨⟨j,c⟩,hj,he⟩ := Finset.mem_image.mp h
      have eq : (j,c)=(i,b) := L.birth_code_injective he
      have hji : j=i := congrArg Prod.fst eq
      subst j
      exact (Finset.mem_product.mp hj).1
  · exact fun h => selected_core_contains_born L S i h b

theorem retain_eq_of_ancestral_closed {A : Type*} (F : ResourceForest A) (K : Finset A)
    (hNodes : K⊆F.nodes) (hClosed : ∀ x∈K,∀ y,F.parent x=some y → y∈K) :
    F.retain K=K := by
  classical
  apply Finset.Subset.antisymm
  · have hPathClose : ∀ {x y},Relation.ReflTransGen F.step x y → y∈K → x∈K := by
      intro x y hPath
      induction hPath with
      | refl => exact id
      | @tail b c _ hbc ih => intro hc; exact ih (hClosed c hc b hbc.2.2)
    intro x hx
    obtain ⟨_,y,hy,hPath⟩ := Finset.mem_filter.mp hx
    exact hPathClose hPath hy
  · intro x hx
    exact Finset.mem_filter.mpr ⟨hNodes hx,x,hx,Relation.ReflTransGen.refl⟩

theorem forward_selected_core_is_closed {m : ℕ} (L : BirthLog m) (S : Finset (Fin m))
    (hParents : ∀ i∈S,L.pivot i∈L.seed∪L.selectedBirthResources S) :
    L.asResourceForest.retain (L.seed∪L.selectedBirthResources S)=
      L.seed∪L.selectedBirthResources S := by
  apply retain_eq_of_ancestral_closed
  · intro e he
    apply L.ordinaryWithin
    exact Finset.union_subset Finset.subset_union_left
      (L.selectedBirthResources_ordinary S) he
  · intro e he f hf
    rcases Finset.mem_union.mp he with he|he
    · have h0 := L.seed_is_root he
      change L.resourceParent e=some f at hf
      rw [h0] at hf
      cases hf
    · obtain ⟨⟨i,b⟩,hi,rfl⟩ := Finset.mem_image.mp he
      change L.resourceParent (L.bornEdge i b)=some f at hf
      have hEq : L.pivot i=f := Option.some.inj ((L.resourceParent_birth i b).symm.trans hf)
      rw [←hEq]
      exact hParents i (Finset.mem_product.mp hi).1

theorem forward_selected_children_later
    (P : Presentation O C g os)
    {m : ℕ} (L : BirthLog m) (S : Finset (Fin m))
    (hParents : ∀ i∈S,L.pivot i∈L.seed∪L.selectedBirthResources S)
    (root : C) (i : Fin m) (hi : i∈S)
    (hFocus : (P.data root).focus={L.bornEdge i false,L.bornEdge i true})
    (prio : Offer → ℝ) (face : Fin m → Offer)
    (hFace : ∀ j∈S,faceVerts (face j)=L.birthVertices j)
    (hClock : ∀ a∈S,∀ b∈S,L.rank (L.label a)<L.rank (L.label b) → prio (face a)≤prio (face b)) :
    ∀ T (j : Fin m),faceVerts T=L.birthVertices j →
      edge (L.parent j false) (L.parent j true)∈(P.data root).focus →
      (∃ b,L.bornEdge j b∈L.asResourceForest.retain (L.seed∪L.selectedBirthResources S)) →
      prio (face i)≤prio T := by
  intro T j hType hP ⟨b,hIn⟩
  rw [forward_selected_core_is_closed L S hParents] at hIn
  have hj := (born_in_selected_core_iff L S j b).mp hIn
  have hF : face j=T := offer_eq_of_verts_eq ((hFace j hj).trans hType.symm)
  rw [←hF]
  apply hClock i hi j hj
  have hN := L.ordinaryWithin (L.bornEdge_ordinary j b)
  have hLt := L.asResourceForest.depth_strict _ hN _ (L.resourceParent_birth j b)
  change L.resourceRank (edge (L.parent j false) (L.parent j true))<
    L.resourceRank (L.bornEdge j b) at hLt
  rw [L.resourceRank_born,
    born_pair_rank_level P L i hFocus _ hP] at hLt
  exact hLt

end
end JSP960.TrueFourCycle
