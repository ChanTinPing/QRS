module

-- Source-only: exact induced-word condition on the geometric augmentation by the absent close.
public import TrueFourCycleAdjacentOpenWordChart
public import TrueFourCycleAdjacentInducedWordChord
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped Classical
noncomputable section

private theorem adjacent_edge_mem_within {U : Finset ℕ} {G : Finset Edge} {x y : ℕ}
    (hx : x∈U) (hy : y∈U) (he : edge x y∈G) : edge x y∈within U G := by
  apply Finset.mem_filter.mpr
  refine ⟨he,?_⟩
  rcases le_total x y with h|h
  · rw [edge_of_le h]
    exact ⟨hx,hy⟩
  · rw [edge_comm,edge_of_le h]
    exact ⟨hy,hx⟩

/-- The dummy is not a real transition. Nonconsecutive internal chords
are forbidden on the real host; the endpoint absence remains a separate
mask, not a hypothesis that the endpoint pair is occupied. -/
theorem adjacent_open_real_word_induced_iff {g : Graph} {v L : ℕ} (hL : 2≤L)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (u : AdjacentOpenRealLabels g v L) :
    let xs := u.val
    let fake := conePathClosure xs
    within (conePathVertices v xs) (fake::g).toFinset=conePathCore v xs ↔
      ∀ i j : Fin (L+1),i.val+1<j.val → ¬(i.val=0 ∧ j.val=L) →
        edge (xs i) (xs j)∉g.toFinset := by
  intro xs fake
  have hVertex (i : Fin (L+1)) : xs i∈conePathVertices v xs :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  have hAnchor : v∈conePathVertices v xs := mem_insert_self _ _
  have hD : xs 0≠xs (Fin.last L) := by
    intro h
    have H : (0:ℕ)=L := congrArg Fin.val (xs.injective h)
    omega
  have hFake : fake.1<fake.2 := by
    change (edge (xs 0) (xs (Fin.last L))).1<(edge (xs 0) (xs (Fin.last L))).2
    rcases lt_or_gt_of_ne hD with h|h
    · rw [edge_of_le h.le]
      exact h
    · rw [edge_comm,edge_of_le h.le]
      exact h
  have hC : ∀ e∈(fake::g).toFinset,e.1<e.2 := by
    intro e he
    rw [List.toFinset_cons] at he
    rcases Finset.mem_insert.mp he with rfl|he
    · exact hFake
    · exact hCanon _ he
  have hCons : g.toFinset⊆(fake::g).toFinset := by
    intro e he
    exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp he))
  have hLiveFake : fake∈(fake::g).toFinset := by rw [List.toFinset_cons]; exact mem_insert_self _ _
  have hContained : conePathCore v xs⊆within (conePathVertices v xs) (fake::g).toFinset := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl|he
    · exact adjacent_edge_mem_within (hVertex 0) (hVertex (Fin.last L)) hLiveFake
    · rcases Finset.mem_union.mp he with he|he
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
        exact adjacent_edge_mem_within hAnchor (hVertex i) (hCons (u.property.1 i))
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
        exact adjacent_edge_mem_within (hVertex i.castSucc) (hVertex i.succ) (hCons (u.property.2 i))
  have hAvoid (i : Fin (L+1)) : v≠xs i := by
    intro he
    have h := hCanon _ (u.property.1 i)
    change (edge v (xs i)).1<(edge v (xs i)).2 at h
    rw [←he,edge_of_le le_rfl] at h
    exact (lt_irrefl v) h
  have hNotFake {i j : Fin (L+1)} (hij : i.val+1<j.val) (hn : ¬(i.val=0∧j.val=L)) :
      edge (xs i) (xs j)≠fake := by
    intro e
    have e' : edge (xs i) (xs j)=edge (xs 0) (xs (Fin.last L)) := e
    rcases edge_eq_iff.mp e' with H|H
    · have hi : i.val=0 := congrArg Fin.val (xs.injective H.1)
      have hj : j.val=L := congrArg Fin.val (xs.injective H.2)
      exact hn ⟨hi,hj⟩
    · have hi : i.val=L := congrArg Fin.val (xs.injective H.1)
      have hj : j.val=0 := congrArg Fin.val (xs.injective H.2)
      omega
  constructor
  · intro h i j hij hn hEdge
    have hIn := adjacent_edge_mem_within (hVertex i) (hVertex j) (hCons hEdge)
    rw [h] at hIn
    rcases Finset.mem_insert.mp hIn with hE|hOther
    · exact hNotFake hij hn hE
    · rcases Finset.mem_union.mp hOther with hSp|hRi
      · obtain ⟨r,_,hr⟩ := Finset.mem_image.mp hSp
        have hx : edge (xs i) (xs j)=edge v (xs r) := hr.symm
        rcases edge_eq_iff.mp hx with hh|hh
        · exact hAvoid i hh.1.symm
        · exact hAvoid j hh.2.symm
      · obtain ⟨r,_,hr⟩ := Finset.mem_image.mp hRi
        have hx : edge (xs i) (xs j)=edge (xs r.castSucc) (xs r.succ) := hr.symm
        rcases edge_eq_iff.mp hx with hh|hh
        · have h₁ : i.val=r.val := congrArg Fin.val (xs.injective hh.1)
          have h₂ : j.val=r.val+1 := congrArg Fin.val (xs.injective hh.2)
          omega
        · have h₁ : i.val=r.val+1 := congrArg Fin.val (xs.injective hh.1)
          have h₂ : j.val=r.val := congrArg Fin.val (xs.injective hh.2)
          omega
  · intro h
    apply cone_induced_of_no_nonconsecutive_chord v xs _ hC hContained
    intro i j hij hN hEdge
    rw [List.toFinset_cons] at hEdge
    rcases Finset.mem_insert.mp hEdge with he|he
    · exact hNotFake hij hN he
    · exact h i j hij hN he

#print axioms adjacent_open_real_word_induced_iff
end
end JSP960.TrueFourCycle
