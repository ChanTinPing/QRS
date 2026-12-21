module

public import BookPrivateCavitySameMStaticTrueDegreeGatePrune
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_canonical_symm (a b : ℕ) : canonicalEdge a b=canonicalEdge b a := by
  simp [canonicalEdge,min_comm,max_comm]

theorem degree_gate_type_completion (x y : ℕ) (T : Offer)
    (he : canonicalEdge x y∈T.edges) :
    ∃ w : ℕ, ({canonicalEdge x y,canonicalEdge y w,canonicalEdge x w}:Finset Edge)=T.edges.toFinset := by
  have hab : canonicalEdge T.a T.b=(T.a,T.b) := by simp [canonicalEdge,T.ab.le]
  have hbc : canonicalEdge T.b T.c=(T.b,T.c) := by simp [canonicalEdge,T.bc.le]
  have hac : canonicalEdge T.a T.c=(T.a,T.c) := by simp [canonicalEdge,(T.ab.trans T.bc).le]
  have h : canonicalEdge x y=(T.a,T.b) ∨ canonicalEdge x y=(T.b,T.c) ∨ canonicalEdge x y=(T.a,T.c) := by
    simpa [Offer.edges] using he
  rcases h with he|he|he
  · have hr := finitePin_canonicalEdge_eq_roles x y T.a T.b (he.trans hab.symm)
    rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨T.c,by simp [hab,hbc,hac,Offer.edges]⟩
    · refine ⟨T.c,?_⟩
      rw [degree_gate_canonical_symm T.b T.a,hab,hac,hbc]
      ext e
      simp [Offer.edges]
      tauto
  · have hr := finitePin_canonicalEdge_eq_roles x y T.b T.c (he.trans hbc.symm)
    rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨T.a,?_⟩
      rw [hbc,degree_gate_canonical_symm T.c T.a,hac,degree_gate_canonical_symm T.b T.a,hab]
      ext e
      simp [Offer.edges]
      tauto
    · refine ⟨T.a,?_⟩
      rw [degree_gate_canonical_symm T.c T.b,hbc,degree_gate_canonical_symm T.b T.a,hab,
        degree_gate_canonical_symm T.c T.a,hac]
      ext e
      simp [Offer.edges]
      tauto
  · have hr := finitePin_canonicalEdge_eq_roles x y T.a T.c (he.trans hac.symm)
    rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨T.b,?_⟩
      rw [hac,degree_gate_canonical_symm T.c T.b,hbc,hab]
      ext e
      simp [Offer.edges]
      tauto
    · refine ⟨T.b,?_⟩
      rw [degree_gate_canonical_symm T.c T.a,hac,hab,degree_gate_canonical_symm T.c T.b,hbc]
      ext e
      simp [Offer.edges]
      tauto

theorem degree_gate_birth_available (s : DegreeGateCoverChart) (e : Edge) (he : e∈s.graph)
    (T : Offer) (hPivot : degreeGatePaintEdge s.φ e∈T.edges) :
    ∃ w : ℕ, (degreeGateSyntheticOffer s e he).edges.toFinset.image
        (degreeGatePaintEdge (Function.update s.φ s.next w))=T.edges.toFinset := by
  obtain ⟨h₁,h₂⟩ := s.ord e he
  have h₀ := h₁.trans h₂
  obtain ⟨w,h⟩ := degree_gate_type_completion (s.φ e.1) (s.φ e.2) T hPivot
  refine ⟨w,?_⟩
  simpa [degreeGateSyntheticOffer,Offer.edges,degreeGatePaintEdge,
    Function.update_of_ne h₀.ne,Function.update_of_ne h₂.ne] using h
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
