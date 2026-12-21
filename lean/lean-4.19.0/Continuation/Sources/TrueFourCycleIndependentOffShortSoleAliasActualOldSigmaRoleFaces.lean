module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldSelectedLocalArms
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem off_short_old_painted_sigma_edges
    (C : DegreeGateCoverChart) (σ : Offer) (hσ : σ∈C.roster) :
    faceEdges (C.physical σ)=
      {edge (C.φ σ.a) (C.φ σ.b), edge (C.φ σ.b) (C.φ σ.c), edge (C.φ σ.a) (C.φ σ.c)} := by
  rw [faceEdges,←C.label σ hσ]
  simp [Offer.edges,degreeGatePaintEdge,RemovalTerminalLaw.canonicalEdge,edge]

/-- Produce the actual σ contribution to the compact seed, in
exact left/right role order. If the formal exits differ, their
common anchor really is the σ top. -/
theorem off_short_old_actual_sigma_distinct_roles
    (C : DegreeGateCoverChart) (σ : Offer) (hσ : σ∈C.roster)
    (s t : Edge) (hS : degreeGateBirthChild σ s) (hT : degreeGateBirthChild σ t)
    (hNe : s≠t) (x : ℕ) (hX₁ : x∈offExposeEndpoints s) (hX₂ : x∈offExposeEndpoints t) :
    let p := C.φ (offShortFormalOther x s)
    let q := C.φ (offShortFormalOther x t)
    x=σ.c ∧ p≠q ∧
    faceEdges (C.physical σ)={edge (C.φ x) p,edge (C.φ x) q,edge p q} := by
  have hFace := off_short_old_painted_sigma_edges C σ hσ
  rcases hS with rfl|rfl <;> rcases hT with rfl|rfl
  · exact (hNe rfl).elim
  · have hX : x=σ.c := by
      simp only [offExposeEndpoints,Prod.fst,Prod.snd,Finset.mem_insert,Finset.mem_singleton] at hX₁ hX₂
      rcases hX₁ with h|h
      · rcases hX₂ with h'|h'
        · exact (σ.ab.ne (h.symm.trans h')).elim
        · exact h'
      · exact h
    subst x
    simp only [offShortFormalOther,Prod.fst,Prod.snd,
      if_neg (σ.ab.trans σ.bc).ne.symm,if_neg σ.bc.ne.symm]
    have hAB : C.φ σ.a≠C.φ σ.b := by
      have he : edge (C.φ σ.a) (C.φ σ.b)∈faceEdges (C.physical σ) := by
        rw [hFace]
        simp
      exact (edge_mem_faceEdges_iff.mp he).2.2
    refine ⟨trivial,hAB,?_⟩
    rw [hFace]
    ext j
    simp only [Finset.mem_insert,Finset.mem_singleton,edge_comm]
    tauto
  · have hX : x=σ.c := by
      simp only [offExposeEndpoints,Prod.fst,Prod.snd,Finset.mem_insert,Finset.mem_singleton] at hX₁ hX₂
      rcases hX₂ with h|h
      · rcases hX₁ with h'|h'
        · exact (σ.ab.ne (h.symm.trans h')).elim
        · exact h'
      · exact h
    subst x
    simp only [offShortFormalOther,Prod.fst,Prod.snd,
      if_neg (σ.ab.trans σ.bc).ne.symm,if_neg σ.bc.ne.symm]
    have hAB : C.φ σ.a≠C.φ σ.b := by
      have he : edge (C.φ σ.a) (C.φ σ.b)∈faceEdges (C.physical σ) := by
        rw [hFace]
        simp
      exact (edge_mem_faceEdges_iff.mp he).2.2
    refine ⟨trivial,hAB.symm,?_⟩
    rw [hFace]
    ext j
    simp only [Finset.mem_insert,Finset.mem_singleton,edge_comm]
    tauto
  · exact (hNe rfl).elim

/-- Shared exit: use the other corner of the actual σ birth as
the extension slot. Its value is recovered by the compact code,
not a new free physical label. -/
theorem off_short_old_actual_sigma_shared_roles
    (C : DegreeGateCoverChart) (σ : Offer) (hσ : σ∈C.roster)
    (s : Edge) (hS : degreeGateBirthChild σ s) (x : ℕ)
    (hX : x∈offExposeEndpoints s) :
    let p := offShortFormalOther x s
    ∃ z∈({σ.a,σ.b,σ.c}:Finset ℕ),
      z≠x ∧ z≠p ∧
      faceEdges (C.physical σ)=
        {edge (C.φ x) (C.φ p),edge (C.φ x) (C.φ z),edge (C.φ p) (C.φ z)} := by
  have hFace := off_short_old_painted_sigma_edges C σ hσ
  rcases hS with rfl|rfl
  · simp only [offExposeEndpoints,Finset.mem_insert,Finset.mem_singleton] at hX
    rcases hX with hx|hx
    · subst x
      exact ⟨σ.b,by simp,σ.ab.ne.symm,by simpa [offShortFormalOther] using σ.bc.ne,by
        rw [hFace]; ext e; simp [offShortFormalOther,edge_comm]; tauto⟩
    · subst x
      exact ⟨σ.b,by simp,σ.bc.ne,by simpa [offShortFormalOther,(σ.ab.trans σ.bc).ne.symm] using σ.ab.ne.symm,by
        rw [hFace]; ext e; simp [offShortFormalOther,(σ.ab.trans σ.bc).ne.symm,edge_comm]; tauto⟩
  · simp only [offExposeEndpoints,Finset.mem_insert,Finset.mem_singleton] at hX
    rcases hX with hx|hx
    · subst x
      exact ⟨σ.a,by simp,σ.ab.ne,by simpa [offShortFormalOther] using (σ.ab.trans σ.bc).ne,by
        rw [hFace]; ext e; simp [offShortFormalOther,edge_comm]; tauto⟩
    · subst x
      exact ⟨σ.a,by simp,(σ.ab.trans σ.bc).ne,by simpa [offShortFormalOther,σ.bc.ne.symm] using σ.ab.ne,by
        rw [hFace]; ext e; simp [offShortFormalOther,σ.bc.ne.symm,edge_comm]; tauto⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
