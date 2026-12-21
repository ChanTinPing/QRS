module

public import TrueFourCyclePreplantedPathCore
@[expose] public section

/-! Source-only reconstruction of the induced cone-path test used by the
actual open-word adapter. The closure edge belongs to the given support. -/
namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped Classical
noncomputable section

theorem cone_induced_of_no_nonconsecutive_chord {L : ℕ}
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (G : Finset Edge)
    (hCanon : ∀ e∈G,e.1<e.2)
    (hContained : conePathCore v xs⊆within (conePathVertices v xs) G)
    (hNoChord : ∀ i j : Fin (L+1),i.val+1<j.val → ¬(i.val=0 ∧ j.val=L) →
      edge (xs i) (xs j)∉G) :
    within (conePathVertices v xs) G=conePathCore v xs := by
  have hSpoke (i : Fin (L+1)) : edge v (xs i)∈conePathCore v xs := by
    apply mem_insert_of_mem
    apply mem_union_left
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have hPath (i j : Fin (L+1)) (hij : i.val<j.val) (he : edge (xs i) (xs j)∈G) :
      edge (xs i) (xs j)∈conePathCore v xs := by
    by_cases hNext : j.val=i.val+1
    · let k : Fin L := ⟨i.val,by omega⟩
      have hi : k.castSucc=i := Fin.ext rfl
      have hj : k.succ=j := Fin.ext hNext.symm
      apply mem_insert_of_mem
      apply mem_union_right
      exact mem_image.mpr ⟨k,mem_univ _,by rw [hi,hj]⟩
    · by_cases hEnds : i.val=0 ∧ j.val=L
      · have hi : i=0 := Fin.ext hEnds.1
        have hj : j=Fin.last L := Fin.ext hEnds.2
        rw [hi,hj]
        exact mem_insert_self _ _
      · exact (hNoChord i j (by omega) hEnds he).elim
  apply Finset.Subset.antisymm _ hContained
  rintro ⟨x,y⟩ h
  obtain ⟨hG,hx,hy⟩ := mem_filter.mp h
  have hxy : x<y := hCanon (x,y) hG
  have hEdge : edge x y∈G := by rw [edge_of_le hxy.le]; exact hG
  rw [←edge_of_le hxy.le]
  change x∈conePathVertices v xs at hx
  change y∈conePathVertices v xs at hy
  simp only [conePathVertices,mem_insert,mem_image,mem_univ,true_and] at hx hy
  rcases hx with rfl|⟨i,rfl⟩ <;> rcases hy with rfl|⟨j,rfl⟩
  · exact (lt_irrefl _ hxy).elim
  · exact hSpoke j
  · rw [edge_comm]
    exact hSpoke i
  · have hij : i.val≠j.val := fun hEq=>
        (ne_of_lt hxy) (congrArg (fun k : Fin (L+1)=>xs k) (Fin.ext hEq))
    rcases lt_or_gt_of_ne hij with hBefore|hAfter
    · exact hPath i j hBefore hEdge
    · rw [edge_comm] at hEdge ⊢
      exact hPath j i hAfter hEdge

#print axioms cone_induced_of_no_nonconsecutive_chord
end
end JSP960.TrueFourCycle