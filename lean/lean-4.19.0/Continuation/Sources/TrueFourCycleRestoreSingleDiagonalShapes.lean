module

public import TrueFourCycleRestoreNoInternal
public import BookSingleSurvivalAllPairPool
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.AllPairPool JSP960.BookPrivateCavity.SameM
open scoped Classical
noncomputable section

/-- With diagonal bd absent, every actually eligible internal face
    is abc or acd. The two potential physical offers are fixed by
    their labels whether or not either is actually live. -/
theorem restore_single_diagonal_shapes {n : ℕ} (a b c d : Fin n) (g : Graph)
    (h : distinctCycle a b c d) (hAbsent : edge b.val d.val∉g) :
    ∃ T U : Offer, faceVerts T={a.val,b.val,c.val} ∧ faceVerts U={a.val,c.val,d.val} ∧
      T≠U ∧
      (∃ e∈T.edges,e∈U.edges) ∧
      ∀ V : Offer, Eligible g V → (nativeRimInternal a b c d V=true ↔ V=T ∨ V=U) := by
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := h
  have h' {i j : Fin n} (hne : i≠j) : i.val≠j.val := fun hh=>hne (Fin.ext hh)
  have hAB := h' hab
  have hAC := h' hac
  have hAD := h' had
  have hBC := h' hbc
  have hBD := h' hbd
  have hCD := h' hcd
  obtain ⟨T,hT⟩ := offer_exists_on_three a.val b.val c.val hAB hAC.symm hBC.symm
  obtain ⟨U,hU⟩ := offer_exists_on_three a.val c.val d.val hAC hAD.symm hCD.symm
  have hBT : b.val∈faceVerts T := by rw [hT]; simp
  have hBU : b.val∉faceVerts U := by rw [hU]; simp [hAB.symm,hBC,hBD]
  have hTU : T≠U := fun he=>hBU (he ▸ hBT)
  have hShared : ∃ e∈T.edges,e∈U.edges := by
    refine ⟨edge a.val c.val,mem_faceEdges.mp (edge_mem_faceEdges_iff.mpr ⟨?_,?_,hAC⟩),
      mem_faceEdges.mp (edge_mem_faceEdges_iff.mpr ⟨?_,?_,hAC⟩)⟩ <;>
      simp [hT,hU]
  refine ⟨T,U,hT,hU,hTU,hShared,?_⟩
  intro V hV
  constructor
  · intro hInternal
    have hS : faceVerts V ⊆ ({a.val,b.val,c.val,d.val} : Finset ℕ) :=
      of_decide_eq_true hInternal
    have hNo : ¬(b.val∈faceVerts V ∧ d.val∈faceVerts V) := by
      rintro ⟨hb,hd⟩
      exact hAbsent (eligible_iff_edges.mp hV (edge b.val d.val)
        (mem_faceEdges.mp (edge_mem_faceEdges_iff.mpr ⟨hb,hd,hBD⟩)))
    by_cases hb : b.val∈faceVerts V
    · have hd : d.val∉faceVerts V := fun hx=>hNo ⟨hb,hx⟩
      have hSub : faceVerts V⊆faceVerts T := by
        intro v hv
        have hW := hS hv
        simp only [mem_insert,mem_singleton] at hW
        rw [hT]
        rcases hW with rfl|rfl|rfl|rfl
        · simp
        · simp
        · simp
        · exact (hd hv).elim
      have hCard : (faceVerts T).card≤(faceVerts V).card := by rw [faceVerts_card,faceVerts_card]
      exact Or.inl (offer_eq_of_verts_eq (eq_of_subset_of_card_le hSub hCard))
    · have hSub : faceVerts V⊆faceVerts U := by
        intro v hv
        have hW := hS hv
        simp only [mem_insert,mem_singleton] at hW
        rw [hU]
        rcases hW with rfl|rfl|rfl|rfl
        · simp
        · exact (hb hv).elim
        · simp
        · simp
      have hCard : (faceVerts U).card≤(faceVerts V).card := by rw [faceVerts_card,faceVerts_card]
      exact Or.inr (offer_eq_of_verts_eq (eq_of_subset_of_card_le hSub hCard))
  · rintro (rfl|rfl)
    · apply decide_eq_true
      rw [hT]
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl <;> simp
    · apply decide_eq_true
      rw [hU]
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl <;> simp

end
end JSP960.TrueFourCycle
