module

public import TrueFourCycleNativeLateOldWordPaid
@[expose] public section

/-! Compress the finite set of old ancestral words by physical
triangle type, not by its repetitions in the old sweeps. All but
at most two gates per terminal retained word admit an interior
positive payment position. A deterministic choice of its owner
word may be made before assigning clocks. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped List BigOperators
noncomputable section

def interiorWordTypes {A : Type*} [DecidableEq A] (w : List A) : Finset A :=
  (w.drop 1).dropLast.toFinset

def boundaryWordTypes {A : Type*} [DecidableEq A] (w : List A) : Finset A :=
  (w.take 1 ++ (w.drop 1).drop ((w.drop 1).length - 1)).toFinset

theorem mem_interiorWordTypes_has_paid_position {A : Type*} [DecidableEq A]
    (w : List A) (a : A) (h : a∈interiorWordTypes w) :
    ∃ i : ℕ, i + 1 < w.length ∧ 0 < i ∧ w[i]?=some a := by
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp h)
  have hlen := hj
  rw [List.length_dropLast,List.length_drop] at hlen
  have hl : (j+1)+1<w.length := by omega
  refine ⟨j+1,hl,by omega,?_⟩
  rw [List.getElem?_eq_getElem (by omega)]
  congr 1
  rw [List.getElem_dropLast,List.getElem_drop] at he
  simpa only [Nat.add_comm] using he

theorem word_types_subset_interior_or_boundaries {A : Type*} [DecidableEq A] (w : List A) :
    w.toFinset⊆interiorWordTypes w∪boundaryWordTypes w := by
  intro a ha
  have ha' := List.mem_toFinset.mp ha
  have hSplit : a∈w.take 1∨a∈w.drop 1 := by
    rw [←List.mem_append,List.take_append_drop]
    exact ha'
  rcases hSplit with hf|hw
  · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_append_left _ hf))
  · have ht : (w.drop 1).dropLast ++ (w.drop 1).drop ((w.drop 1).length - 1)=w.drop 1 := by
      rw [List.dropLast_eq_take,List.take_append_drop]
    rw [←ht,List.mem_append] at hw
    rcases hw with hi|hh
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hi)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_append_right _ hh))

theorem boundaryWordTypes_card {A : Type*} [DecidableEq A] (w : List A) :
    (boundaryWordTypes w).card≤2 := by
  unfold boundaryWordTypes
  refine (List.toFinset_card_le _).trans ?_
  simp only [List.length_append,List.length_take,List.length_drop]
  omega

variable {os : List Offer} {m : ℕ} {ban : Finset Offer}
local instance : DecidableEq (OfferType (trimOffers os ban)) := Classical.decEq _

theorem retained_birth_type_found_among_old_prototypes
    (L : BirthLog m) (M : Finset Edge)
    (w : Edge→List (OfferType (trimOffers os ban)))
    (hw : ∀ q∈M,RegisteredPortWord L ban q (w q))
    (i : Fin m) (hi : i∈L.retainedBirths M) :
    ∃ T, T∈M.biUnion (fun q=>(w q).reverse.toFinset) ∧ faceVerts T.val=L.birthVertices i := by
  classical
  obtain ⟨_,b,hB⟩ := Finset.mem_filter.mp hi
  obtain ⟨_,q,hQ,hPath⟩ := Finset.mem_filter.mp hB
  obtain ⟨u,hu,hReg⟩ := registeredPortWord_ancestor_has_suffix L (hw q hQ) _ hPath
  generalize hF : L.bornEdge i b=f at hReg
  cases hReg with
  | root hSeed =>
    exact (L.bornEdge_not_seed i b (hF.symm ▸ hSeed)).elim
  | @born j c T ts hShape hAnc =>
    have hb : (i,b)=(j,c) := L.birth_code_injective hF
    have hIJ : i=j := congrArg Prod.fst hb
    subst j
    refine ⟨T,Finset.mem_biUnion.mpr ⟨q,hQ,List.mem_toFinset.mpr (List.mem_reverse.mpr ?_)⟩,hShape⟩
    obtain ⟨rest,hrest⟩ := hu
    rw [←hrest]
    exact List.mem_append_right _ List.mem_cons_self

set_option maxHeartbeats 2100000 in
theorem actual_retained_old_bans_need_at_most_two_unpaid_per_endpoint_word
    (L : BirthLog m) (M : Finset Edge)
    (w : Edge→List (OfferType (trimOffers os ban)))
    (hw : ∀ q∈M,RegisteredPortWord L ban q (w q)) :
    let paid := M.biUnion (fun q=>interiorWordTypes (w q).reverse)
    (L.retainedBirths M).card≤paid.card+2*M.card ∧
      ∀ T∈paid,∃ q∈M,∃ i : ℕ, i + 1 < (w q).reverse.length ∧
        0 < i ∧ (w q).reverse[i]?=some T := by
  classical
  intro paid
  let endG := M.biUnion (fun q=>boundaryWordTypes (w q).reverse)
  let U := M.biUnion (fun q=>(w q).reverse.toFinset)
  have hInject : (L.retainedBirths M).card≤U.card := by
    have hLift (i : L.retainedBirths M) : ∃ T, T∈U ∧ faceVerts T.val=L.birthVertices i :=
      retained_birth_type_found_among_old_prototypes L M w hw i i.property
    choose val hMem hKey using hLift
    have hmap : Function.Injective (fun i : L.retainedBirths M=>(⟨val i,hMem i⟩ : U)) := by
      intro a b he
      apply Subtype.ext
      apply L.birthVertices_injective
      rw [←hKey a,←hKey b]
      exact congrArg (fun z : U=>faceVerts z.val.val) he
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hmap
  have hSub : U⊆paid∪endG := by
    intro T hT
    obtain ⟨q,hq,hW⟩ := Finset.mem_biUnion.mp hT
    rcases Finset.mem_union.mp (word_types_subset_interior_or_boundaries (w q).reverse hW) with hI|hB
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q,hq,hI⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,hq,hB⟩)
  have hEnds : endG.card≤2*M.card := by
    rw [Nat.mul_comm]
    refine Finset.card_biUnion_le_card_mul _ _ _ ?_
    intro q _
    exact boundaryWordTypes_card (w q).reverse
  refine ⟨hInject.trans ((Finset.card_le_card hSub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hEnds _))),?_⟩
  intro T hT
  obtain ⟨q,hq,hI⟩ := Finset.mem_biUnion.mp hT
  obtain ⟨i,hi,hpos,hEq⟩ := mem_interiorWordTypes_has_paid_position (w q).reverse T hI
  exact ⟨q,hq,i,hi,hpos,hEq⟩

end
end JSP960.TrueFourCycle
