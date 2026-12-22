module

public import TrueFourCycleIndependentOffShortTrueRootForkAbsoluteTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- A second occurrence of a positive ancestor type can only be
read on an immediate child if the full positive support paints
injectively. A positive intervening birth would make the terminal
formal vertex larger than all three vertices of the earlier type. -/
theorem off_short_native_nested_injective_no_intervening_birth
    (C : DegreeGateCoverChart) (U : Finset ℕ)
    (t u : Offer) (ht : t∈C.roster) (hu : u∈C.roster)
    (p : Edge) (hChild : degreeGateBirthChild t p)
    (W : List (Offer×Edge)) (hW : OffShortAtlasArm C p W (degreeGateBirthParent u))
    (hType : C.physical t=C.physical u)
    (hInj : Set.InjOn C.φ (↑U : Set ℕ))
    (hUT : ({t.a,t.b,t.c}:Finset ℕ)⊆U) (hUb : u.b∈U) :
    W=[] := by
  have hUb₀ : C.φ u.b∈faceVerts (C.physical t) := by
    rw [hType]
    have hEdge : edge (C.φ u.a) (C.φ u.b)∈faceEdges (C.physical u) := by
      rw [off_short_old_painted_sigma_edges C u hu]
      simp
    exact (edge_mem_faceEdges_iff.mp hEdge).2.1
  have hFace : faceVerts (C.physical t)={C.φ t.a,C.φ t.b,C.φ t.c} := by
    have hEdges := off_short_old_painted_sigma_edges C t ht
    have hAB : edge (C.φ t.a) (C.φ t.b)∈faceEdges (C.physical t) := by rw [hEdges]; simp
    have hAC : edge (C.φ t.a) (C.φ t.c)∈faceEdges (C.physical t) := by rw [hEdges]; simp
    have hBC : edge (C.φ t.b) (C.φ t.c)∈faceEdges (C.physical t) := by rw [hEdges]; simp
    obtain ⟨ha,hb,hab⟩ := edge_mem_faceEdges_iff.mp hAB
    obtain ⟨_,hc,hac⟩ := edge_mem_faceEdges_iff.mp hAC
    have hbc := (edge_mem_faceEdges_iff.mp hBC).2.2
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl|rfl <;> assumption
    · simp [faceVerts_card,hab,hac,hbc]
  rw [hFace] at hUb₀
  have hLe : u.b≤t.c := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hUb₀
    rcases hUb₀ with ha|hb|hc
    · exact (hInj hUb (hUT (by simp)) ha).le.trans (t.ab.trans t.bc).le
    · exact (hInj hUb (hUT (by simp)) hb).le.trans t.bc.le
    · exact (hInj hUb (hUT (by simp)) hc).le
  have hMono (p f : Edge) (W : List (Offer×Edge)) (hArm : OffShortAtlasArm C p W f) :
      p.2≤f.2 ∧ (W≠[]→p.2<f.2) := by
    induction hArm with
    | empty => simp
    | step ht hc hTail ih =>
      have hStep := (degree_gate_tree_parent_decreases C _ _ ht hc).2
      exact ⟨hStep.le.trans ih.1,fun _=>hStep.trans_le ih.1⟩
  by_contra hne
  have hp := (hMono p (degreeGateBirthParent u) W hW).2 hne
  rw [degree_gate_child_top t p hChild] at hp
  exact not_le_of_gt hp hLe

/-- Direct readout of the immediate-child parent omission; the
prefix may be arbitrary, but the candidate type equals the last
literal positive offer read. -/
theorem off_short_native_nested_last_type_forbidden
    (T : Finset Offer) (d : ℕ) (e f : Edge) (τ : Offer) (P : DegreeGateWord) :
    (P++[(τ,f)],τ)∉degreeGateDirectRoster T d e none := by
  intro h
  have hOmit := ((degree_gate_direct_roster_spec T d e none (P++[(τ,f)]) τ).mp h).2.2.2.1
  exact hOmit (by simp [degreeGateWordLast])

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
