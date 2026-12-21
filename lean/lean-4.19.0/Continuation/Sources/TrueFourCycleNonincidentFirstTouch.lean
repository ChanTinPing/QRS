module

public import TrueFourCycleForwardEnumeration
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
noncomputable section

/-- At the first triangle to touch the fourth root, an outside endpoint
is inherited along the shared edge. This gives the cross-edge selected
by the stopped support lemma. The bans are on physical triangle types,
not on the clock ordering. -/
theorem first_nonincident_touch_has_cross_edge
    (roots : Finset ℕ) (y : ℕ) (hy : y∈roots)
    (base : Offer) (word : List Offer) (hbase : y∉faceVerts base)
    (hLinks : forwardOrdinaryLinks base word)
    (hBan : ∀ T∈word, ¬faceVerts T⊆roots)
    (hCanon : ∀ T∈word,∀ e∈faceEdges T,e.1<e.2)
    (hReach : ∃ T∈word,y∈faceVerts T) :
    ∃ pre T post prev x,
      word=pre++T::post ∧ prev∈base::pre ∧
      (∀ U∈pre,y∉faceVerts U) ∧ y∈faceVerts T ∧ x∉roots ∧
      x∈faceVerts prev ∧ edge x y∈faceEdges T := by
  classical
  induction word generalizing base with
  | nil => simp at hReach
  | cons T ts ih =>
      have hl : ¬Disjoint (faceEdges base) (faceEdges T) ∧ forwardOrdinaryLinks T ts := hLinks
      by_cases hyT : y∈faceVerts T
      · obtain ⟨z,hzB,hzT⟩ := Finset.not_disjoint_iff.mp hl.1
        obtain ⟨haB,hbB⟩ := face_edge_endpoints hzB
        obtain ⟨haT,hbT⟩ := face_edge_endpoints hzT
        have hab : z.1≠z.2 := (hCanon T List.mem_cons_self z hzT).ne
        have hay : z.1≠y := fun h=>hbase (h ▸ haB)
        have hby : z.2≠y := fun h=>hbase (h ▸ hbB)
        have hV : faceVerts T=({z.1,z.2,y}:Finset ℕ) := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro v hv
            simp only [Finset.mem_insert,Finset.mem_singleton] at hv
            rcases hv with rfl|rfl|rfl <;> assumption
          · rw [faceVerts_card]
            simp [hab,hay,hby]
        obtain ⟨x,hxT,hxR⟩ : ∃ x∈faceVerts T,x∉roots := by
          by_contra h
          apply hBan T List.mem_cons_self
          intro x hx
          by_contra hx'
          exact h ⟨x,hx,hx'⟩
        have hxBase : x∈faceVerts base := by
          rw [hV] at hxT
          simp only [Finset.mem_insert,Finset.mem_singleton] at hxT
          rcases hxT with rfl|rfl|rfl
          · exact haB
          · exact hbB
          · exact False.elim (hxR hy)
        exact ⟨[],T,ts,base,x,rfl,List.mem_cons_self,by simp,hyT,hxR,hxBase,
          edge_mem_faceEdges_iff.mpr ⟨hxT,hyT,fun h=>hxR (h.symm ▸ hy)⟩⟩
      · have hReach' : ∃ U∈ts,y∈faceVerts U := by
          obtain ⟨U,hU,hU'⟩ := hReach
          rcases List.mem_cons.mp hU with rfl|h
          · exact False.elim (hyT hU')
          · exact ⟨U,h,hU'⟩
        obtain ⟨pre,U,post,prev,x,he,hprev,hPre,hY,hx,hB,hEdge⟩ :=
          ih T hyT hl.2 (fun V hV=>hBan V (List.mem_cons_of_mem _ hV))
            (fun V hV=>hCanon V (List.mem_cons_of_mem _ hV)) hReach'
        refine ⟨T::pre,U,post,prev,x,?_,List.mem_cons_of_mem _ hprev,?_,hY,hx,hB,hEdge⟩
        · simpa only [List.cons_append] using congrArg (List.cons T) he
        · intro V hV
          rcases List.mem_cons.mp hV with rfl|h
          · exact hyT
          · exact hPre V h

end
end JSP960.TrueFourCycle
