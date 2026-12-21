module

public import BookPrivateCavitySameMStaticTrueDegreeAuxL2Log
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators Classical
noncomputable section

def degreeAuxInducedEdges (E : Finset (ℕ×ℕ)) (S : Finset ℕ) : Finset (ℕ×ℕ) :=
  E.filter fun x=>x.1∈S ∧ x.2∈S

def degreeAuxIncoming (E : Finset (ℕ×ℕ)) (j : ℕ) : Finset (ℕ×ℕ) :=
  E.filter fun x=>x.2=j

theorem degree_aux_incoming_card_sum (E : Finset (ℕ×ℕ)) (S : Finset ℕ)
    (h : ∀ e∈E,e.2∈S) :
    E.card=∑ j∈S,(degreeAuxIncoming E j).card := by
  classical
  let A (j : ℕ) := degreeAuxIncoming E j
  have hEq : S.biUnion A = E := by
    ext x
    simp only [mem_biUnion, A, degreeAuxIncoming,mem_filter]
    constructor
    · rintro ⟨j,_,hx,_⟩
      exact hx
    · intro hx
      exact ⟨x.2,h x hx,hx,rfl⟩
  rw [←hEq]
  -- Partition by the unique later endpoint.
  have hDisj : Set.PairwiseDisjoint (↑S : Set ℕ) A := by
    intro x hx y hy hxy
    apply disjoint_left.mpr
    intro e he he'
    have he1 := (mem_filter.mp he).2
    have he2 := (mem_filter.mp he').2
    exact hxy (he1.symm.trans he2)
  change _ = ∑ j∈S,(degreeAuxIncoming (S.biUnion A) j).card
  have hep (j : ℕ) (hj : j∈S) : degreeAuxIncoming (S.biUnion A) j=A j := by
    rw [hEq]
  rw [card_biUnion hDisj]
  exact sum_congr rfl fun j hj => (congrArg Finset.card (hep j hj)).symm

/-- A rooted parent-order graph with at most two parents per label,
plus at most one extra edge, has at most 2s edges on a root and s
other labels. The first selected label after the root has at most one
parent inside the selected set, which pays for the extra edge. -/
theorem degree_aux_rooted_two_tree_extra_overlap (E X : Finset (ℕ×ℕ)) (S : Finset ℕ)
    (h0 : 0∈S) (hOrd : ∀ e∈E,e.1<e.2) (hXOrd : ∀ e∈X,e.1<e.2)
    (hPar : ∀ j,(degreeAuxIncoming E j).card≤2) (hX : X.card≤1) :
    (degreeAuxInducedEdges (E∪X) S).card≤2*(S.card-1) := by
  classical
  by_cases hEmpty : (S.erase 0).Nonempty
  · let j := (S.erase 0).min' hEmpty
    let E' := degreeAuxInducedEdges E S
    have hj : j∈S.erase 0 := Finset.min'_mem _ _
    have hRoot : degreeAuxIncoming E' 0 = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro e he
      obtain ⟨hEe,he0⟩ := Finset.mem_filter.mp he
      have h := hOrd e (mem_filter.mp hEe).1
      omega
    have hSub : degreeAuxIncoming E' j⊆{(0,j)} := by
      intro e he
      obtain ⟨hEe,hej⟩ := Finset.mem_filter.mp he
      obtain ⟨hEE,hES,_⟩ := Finset.mem_filter.mp hEe
      have h := hOrd e hEE
      have he0 : e.1=0 := by
        by_cases hh : e.1=0
        · exact hh
        · have hl := Finset.min'_le (S.erase 0) e.1 (mem_erase.mpr ⟨hh,hES⟩)
          change j≤e.1 at hl
          omega
      exact mem_singleton.mpr (Prod.ext he0 hej)
    have hSpecial : (degreeAuxIncoming E' j).card≤1 := by simpa using card_le_card hSub
    have hAll (i : ℕ) : (degreeAuxIncoming E' i).card≤2 :=
      (card_le_card (fun e he=>mem_filter.mpr
        ⟨(mem_filter.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩)).trans (hPar i)
    have hSum := degree_aux_incoming_card_sum E' S
      (fun e he => (mem_filter.mp he).2.2)
    have H0 : (S.erase 0).card = S.card-1 := card_erase_of_mem h0
    have H1 : ((S.erase 0).erase j).card = (S.erase 0).card-1 := card_erase_of_mem hj
    have hRest : (∑ i∈(S.erase 0).erase j,(degreeAuxIncoming E' i).card) ≤
        ((S.erase 0).erase j).card*2 := by
      simpa using (sum_le_sum (s:=(S.erase 0).erase j) (fun i _=>hAll i))
    rw [←sum_erase_add _ _ h0,hRoot,card_empty,add_zero,←sum_erase_add _ _ hj] at hSum
    have hX' : (degreeAuxInducedEdges X S).card≤1 :=
      (card_filter_le _ _).trans hX
    have hUnion : degreeAuxInducedEdges (E∪X) S=E'∪degreeAuxInducedEdges X S := by
      ext e
      simp only [degreeAuxInducedEdges,E',mem_filter,mem_union]
      tauto
    rw [hUnion]
    have hUnionC := card_union_le (s:=E') (t:=degreeAuxInducedEdges X S)
    have hPOS : 1≤(S.erase 0).card := hEmpty.card_pos
    omega
  · have hS : S⊆{0} := by
      intro j hj
      by_cases h : j=0
      · simpa using h
      · exact False.elim (hEmpty ⟨j,mem_erase.mpr ⟨h,hj⟩⟩)
    have hE : degreeAuxInducedEdges (E∪X) S=∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro e he
      obtain ⟨hu,h1,h2⟩ := mem_filter.mp he
      have hu1 := mem_singleton.mp (hS h1)
      have hu2 := mem_singleton.mp (hS h2)
      rcases mem_union.mp hu with h|h
      · have := hOrd e h; omega
      · have := hXOrd e h; omega
    rw [hE,card_empty]
    exact Nat.zero_le _
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
