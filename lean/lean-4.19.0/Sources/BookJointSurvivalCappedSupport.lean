module

public import BookJointSurvivalCappedStar
@[expose] public section

/-! Capped overshoot support retains exactly the selected prefix extras
and both native spokes for the final newborn vertex, even though no clock
payment is sought for its unexecuted child query. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open PhysicalInvocation

theorem firstIntroductions_fresh_suffix {O C : Type*} {g : Graph} {os : List Offer}
    (P : Presentation O C g os) (seen : Finset ℕ) (xs : List (Action C O))
    (c : C) (o : O) (hz : (visit P c o).third ∉ advance P seen xs) :
    firstIntroductions seen (timelineVisits P (xs++[Action.invoke c o])) =
      firstIntroductions seen (timelineVisits P xs) ++ [visit P c o] := by
  have hz' : (visit P c o).third ∉ seenAfter seen (timelineVisits P xs) := by
    rwa [advance_eq_seenAfter] at hz
  rw [timelineVisits_append,firstIntroductions_append]
  change _ ++ firstIntroductions _ [visit P c o] = _
  simp [firstIntroductions,hz']

def crossingSpokes (v : PivotVisit) : Finset Edge :=
  {edge v.third (v.pivot false),edge v.third (v.pivot true)}

theorem crossingSpokes_card (v : PivotVisit) : (crossingSpokes v).card = 2 := by
  have hN : edge v.third (v.pivot false) ≠ edge v.third (v.pivot true) := by
    intro h
    rcases edge_eq_iff.mp h with h | h
    · exact v.pivot_ne h.2
    · exact v.third_ne true h.1
  simp [crossingSpokes,hN]

theorem crossingSpokes_touch (v : PivotVisit) (e : Edge) (he : e ∈ crossingSpokes v) :
    e.1 = v.third ∨ e.2 = v.third := by
  have h (c : Bool) : (edge v.third (v.pivot c)).1 = v.third ∨
      (edge v.third (v.pivot c)).2 = v.third := by
    rcases le_total v.third (v.pivot c) with h | h
    · exact Or.inl (by simp [edge_of_le h])
    · exact Or.inr (by rw [edge_comm,edge_of_le h])
  simp only [crossingSpokes,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact h false
  · exact h true

set_option maxHeartbeats 800000 in
theorem crossing_exact_scaffold {O C : Type*} {g : Graph} {os : List Offer}
    (P : Presentation O C g os)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ}
    {xs : List (Action C O)} {c : C} {o : O}
    (h : Chronology P seen (xs++[Action.invoke c o]))
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hz : (visit P c o).third ∉ advance P seen xs)
    (K : Finset Edge) (hK : K ⊆ extraSnapshot P seed seen (xs++[Action.invoke c o])) :
    let L := (h.prefix P).birthLog P hHost hCanon hSeed
    ∀ births : Finset (Fin (firstIntroductions seen (timelineVisits P xs)).length),
      let W := L.scaffold births K ∪ crossingSpokes (visit P c o)
      W ⊆ g.toFinset ∧ W.card = seed.card+K.card+2*(births.card+1) := by
  classical
  intro L births W
  let Wold := seed ∪ L.selectedBirthResources births
  let Wnew := crossingSpokes (visit P c o)
  have hBefore : Wold ⊆ within (advance P seen xs) g.toFinset := by
    intro e he
    have hSub : Wold ⊆ L.ordinary := Finset.union_subset Finset.subset_union_left
      (L.selectedBirthResources_ordinary births)
    have hOld := L.ordinaryWithin (hSub he)
    have hPast : L.enrolled = advance P seen xs := (h.prefix P).birthLog_enrolled P hHost hCanon hSeed
    change e ∈ within L.enrolled g.toFinset at hOld
    rwa [hPast] at hOld
  have hOldNew : Disjoint Wold Wnew := by
    apply Finset.disjoint_left.mpr
    intro e he hnew
    obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp (hBefore he)
    rcases crossingSpokes_touch (visit P c o) e hnew with hZ | hZ
    · exact hz (hZ ▸ h₁)
    · exact hz (hZ ▸ h₂)
  have hOldList {f : Edge} (hf : f ∈ Wold) :
      f ∈ seed ∪ listedBirthEdges (firstIntroductions seen (timelineVisits P (xs++[Action.invoke c o]))) := by
    rcases Finset.mem_union.mp hf with hseed | hborn
    · exact Finset.mem_union_left _ hseed
    · obtain ⟨⟨i,b⟩,_,he⟩ := Finset.mem_image.mp hborn
      let v := (firstIntroductions seen (timelineVisits P xs)).get i
      have hV : v ∈ firstIntroductions seen (timelineVisits P (xs++[Action.invoke c o])) := by
        rw [firstIntroductions_fresh_suffix P seen xs c o hz]
        exact List.mem_append_left _ (List.get_mem ..)
      exact Finset.mem_union_right _ (mem_listedBirthEdges.mpr ⟨v,hV,b,he⟩)
  have hNewList {f : Edge} (hf : f ∈ Wnew) :
      f ∈ seed ∪ listedBirthEdges (firstIntroductions seen (timelineVisits P (xs++[Action.invoke c o]))) := by
    have hF : ∃ b, edge (visit P c o).third ((visit P c o).pivot b) = f := by
      simp only [Wnew,crossingSpokes,Finset.mem_insert,Finset.mem_singleton] at hf
      rcases hf with he | he
      · exact ⟨false,he.symm⟩
      · exact ⟨true,he.symm⟩
    obtain ⟨b,hb⟩ := hF
    rw [firstIntroductions_fresh_suffix P seen xs c o hz]
    exact Finset.mem_union_right _ (mem_listedBirthEdges.mpr
      ⟨visit P c o,List.mem_append_right _ List.mem_cons_self,b,hb⟩)
  have hKOld : Disjoint Wold K := by
    apply Finset.disjoint_left.mpr
    intro e he hKe
    exact (Finset.mem_sdiff.mp (hK hKe)).2 (hOldList he)
  have hKNew : Disjoint K Wnew := by
    apply Finset.disjoint_left.mpr
    intro e hKe he
    exact (Finset.mem_sdiff.mp (hK hKe)).2 (hNewList he)
  have hAll : Disjoint (Wold ∪ K) Wnew := Finset.disjoint_union_left.mpr ⟨hOldNew,hKNew⟩
  have hCont (e : Edge) (he : e ∈ Wnew) : e ∈ g.toFinset := by
    have hCat := (show Chronology P seen (xs++Action.invoke c o::[]) from h).at_invoke P
    have hy := hHost (P.kind o) (P.sound c o hCat.1).1
    apply hy
    rw [← (visit_spec P hCat.1).1]
    simp only [Wnew,crossingSpokes,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact (visit P c o).spoke_in_face false
    · exact (visit P c o).spoke_in_face true
  refine ⟨?_,?_⟩
  · exact Finset.union_subset (Finset.union_subset (hBefore.trans (Finset.filter_subset _ _))
      (fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hK he)).1).1)) hCont
  · change ((Wold ∪ K) ∪ Wnew).card = _
    rw [Finset.card_union_of_disjoint hAll,Finset.card_union_of_disjoint hKOld]
    have hWold : Wold.card = seed.card+2*births.card := by
      change (L.seed ∪ L.selectedBirthResources births).card = L.seed.card+2*births.card
      rw [Finset.card_union_of_disjoint (L.selectedBirthResources_disjoint_seed births)]
      exact congrArg (fun k : ℕ => L.seed.card + k) (L.selectedBirthResources_card births)
    rw [hWold,show Wnew.card = 2 from crossingSpokes_card _]
    omega

end JSP960.BookJointSurvival.Timeline
