module

public import BookJointSurvivalBirthTimeOrder
@[expose] public section

/-! Convert the strictly ordered physical chain resources into distinct
clock types. The only potential duplicated clock is the turn at which
both spokes of one birth are retained. Such births are charged to
distinct chain roots and can have their one factor omitted. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess

noncomputable def BirthLog.retainedTwins {m : ℕ} (L : BirthLog m) (marks : Finset Edge) : Finset (Fin m) :=
  Finset.univ.filter (fun i =>
    L.bornEdge i false ∈ L.asResourceForest.retain marks ∧
    L.bornEdge i true ∈ L.asResourceForest.retain marks)

theorem BirthLog.twin_pivot_is_cut {m : ℕ} (L : BirthLog m) (marks : Finset Edge)
    (i : Fin m) (hi : i ∈ L.retainedTwins marks) :
    edge (L.parent i false) (L.parent i true) ∈ L.asResourceForest.cutpoints marks := by
  classical
  simp only [BirthLog.retainedTwins,Finset.mem_filter,Finset.mem_univ,true_and] at hi
  let e := edge (L.parent i false) (L.parent i true)
  have hPar (b : Bool) : L.asResourceForest.parent (L.bornEdge i b) = some e :=
    L.resourceParent_birth i b
  have he := L.asResourceForest.retain_closed marks _ hi.1 e (hPar false)
  have hM (b : Bool) :
      L.bornEdge i b ∈ children (L.asResourceForest.retain marks) L.asResourceForest.parent e := by
    simp only [children,Finset.mem_filter,hPar,and_true]
    cases b
    · exact hi.1
    · exact hi.2
  have hNe : L.bornEdge i false ≠ L.bornEdge i true := by
    intro h
    have heq : (i,false) = (i,true) := L.birth_code_injective h
    cases (congrArg Prod.snd heq : false = true)
  have hh : 2 ≤ (children (L.asResourceForest.retain marks) L.asResourceForest.parent e).card :=
    Finset.one_lt_card.mpr ⟨_,hM false,_,hM true,hNe⟩
  change e ∈ L.asResourceForest.cutpoints marks
  simp only [ResourceForest.cutpoints,Finset.mem_union,branches,Finset.mem_filter]
  exact Or.inr ⟨he,hh⟩

theorem BirthLog.twins_paid_by_chains {m : ℕ} (L : BirthLog m) (marks : Finset Edge) :
    (L.retainedTwins marks).card ≤
      (roots (L.asResourceForest.chainForest marks).nodes
        (L.asResourceForest.chainForest marks).parent).card := by
  classical
  let U := L.asResourceForest
  apply Finset.card_le_card_of_injOn (fun i => L.bornEdge i false)
  · intro i hi
    have hR := (Finset.mem_filter.mp hi).2.1
    have hSome : L.resourceParent (L.bornEdge i false) = some (edge (L.parent i false) (L.parent i true)) :=
      L.resourceParent_birth i false
    have hNode : L.bornEdge i false ∈ (U.chainForest marks).nodes := by
      apply (U.mem_chainNodes_iff marks _).mpr
      refine ⟨hR,?_⟩
      change L.resourceParent (L.bornEdge i false) ≠ none
      simp [hSome]
    have hP : (U.chainForest marks).parent (L.bornEdge i false) = none := by
      cases hp : U.chainUp marks (L.bornEdge i false)
      · exact hp
      · obtain ⟨hE,hCut⟩ := (U.chainUp_iff marks _ _).mp hp
        have hz := Option.some.inj (hSome.symm.trans hE)
        exact (hCut (hz ▸ L.twin_pivot_is_cut marks i hi)).elim
    change L.bornEdge i false ∈ (U.chainForest marks).nodes.filter
      (fun x => (U.chainForest marks).parent x = none)
    rw [Finset.mem_filter]
    exact ⟨hNode,hP⟩
  · intro i _ j _ h
    have hh : (i,false) = (j,false) := L.birth_code_injective h
    exact congrArg Prod.fst hh

theorem BirthLog.retained_single_born_inj {m : ℕ} (L : BirthLog m) (marks : Finset Edge)
    {i j : Fin m} {a b : Bool}
    (hi : i ∉ L.retainedTwins marks)
    (ha : L.bornEdge i a ∈ L.asResourceForest.retain marks)
    (hb : L.bornEdge j b ∈ L.asResourceForest.retain marks)
    (hSameIndex : i = j) : L.bornEdge i a = L.bornEdge j b := by
  subst j
  have he : a = b := by
    by_contra h
    apply hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    cases a <;> cases b
    · exact (h rfl).elim
    · exact ⟨ha,hb⟩
    · exact ⟨hb,ha⟩
    · exact (h rfl).elim
  rw [he]

theorem BirthLog.birthVertices_injective {m : ℕ} (L : BirthLog m) :
    Function.Injective L.birthVertices := by
  intro i j h
  have hii : L.label i ∈ L.birthVertices i := by simp [BirthLog.birthVertices]
  have hjj : L.label j ∈ L.birthVertices j := by simp [BirthLog.birthVertices]
  rw [h] at hii
  rw [← h] at hjj
  have h1 : L.rank (L.label i) ≤ L.rank (L.label j) := by
    simp only [BirthLog.birthVertices,Finset.mem_insert,Finset.mem_singleton] at hii
    rcases hii with h | h | h
    · rw [h]
    · rw [h]
      exact (L.older j false).le
    · rw [h]
      exact (L.older j true).le
  have h2 : L.rank (L.label j) ≤ L.rank (L.label i) := by
    simp only [BirthLog.birthVertices,Finset.mem_insert,Finset.mem_singleton] at hjj
    rcases hjj with h | h | h
    · rw [h]
    · rw [h]
      exact (L.older i false).le
    · rw [h]
      exact (L.older i true).le
  exact L.labelInj (L.rankInj _ _ (L.freshRank i) (le_antisymm h1 h2))

theorem BirthLog.retained_distinct_clock_types {m : ℕ} (L : BirthLog m) (marks : Finset Edge)
    {i j : Fin m} {a b : Bool} {S T : Offer}
    (hs : L.ownsType (L.bornEdge i a) S) (ht : L.ownsType (L.bornEdge j b) T)
    (hi : i ∉ L.retainedTwins marks)
    (ha : L.bornEdge i a ∈ L.asResourceForest.retain marks)
    (hb : L.bornEdge j b ∈ L.asResourceForest.retain marks)
    (hST : S = T) : L.bornEdge i a = L.bornEdge j b := by
  obtain ⟨k,c,hE,hV⟩ := hs
  obtain ⟨l,d,hE',hV'⟩ := ht
  have hI : (i,a) = (k,c) := L.birth_code_injective hE
  have hJ : (j,b) = (l,d) := L.birth_code_injective hE'
  have hi' : i = k := congrArg Prod.fst hI
  have hj' : j = l := congrArg Prod.fst hJ
  have hEq : L.birthVertices k = L.birthVertices l := hV.symm.trans (hST ▸ hV')
  have hIdx : i = j := hi'.trans ((L.birthVertices_injective hEq).trans hj'.symm)
  exact L.retained_single_born_inj marks hi ha hb hIdx

end JSP960.BookJointSurvival
