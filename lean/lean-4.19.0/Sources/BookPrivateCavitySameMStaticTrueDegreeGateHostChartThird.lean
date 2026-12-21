module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostForkRecognize
public import BookPrivateCavitySameMStaticTrueDegreeGatePhysicalPaidCases
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_painted_birth_third (C : DegreeGateCoverChart) (t : Offer) (ht : t∈C.roster) :
    degreeGateThird (degreeGatePaintEdge C.φ (degreeGateBirthParent t)) (C.physical t) = C.φ t.c := by
  let a := C.φ t.a
  let b := C.φ t.b
  let c := C.φ t.c
  let e := canonicalEdge a b
  let p := C.physical t
  have hP (e : Edge) (he : e∈t.edges) : degreeGatePaintEdge C.φ e∈p.edges := by
    have H := mem_image_of_mem (degreeGatePaintEdge C.φ) (List.mem_toFinset.mpr he)
    rw [C.label t ht] at H
    exact List.mem_toFinset.mp H
  have ha : canonicalEdge a c∈p.edges := hP (t.a,t.c) (by simp [Offer.edges])
  have hb : canonicalEdge b c∈p.edges := hP (t.b,t.c) (by simp [Offer.edges])
  have he : e∈p.edges := hP (t.a,t.b) (by simp [Offer.edges])
  have hNe (x y : ℕ) (h : canonicalEdge x y∈p.edges) : x≠y := by
    intro H
    subst y
    simp only [canonicalEdge,min_self,max_self] at h
    simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h
    · have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      exact p.ab.ne (h₁.symm.trans h₂)
    · have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      exact p.bc.ne (h₁.symm.trans h₂)
    · have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      exact (p.ab.trans p.bc).ne (h₁.symm.trans h₂)
  have hab := hNe a b he
  have hac := hNe a c ha
  have hbc := hNe b c hb
  have hne : canonicalEdge a c≠e := by
    intro h
    rcases degree_gate_canonical_pair_cases a c a b h with ⟨_,h⟩|⟨h,_⟩
    · exact hbc h.symm
    · exact hab h
  have hChild : canonicalEdge a c∈p.edges.toFinset.erase e :=
    mem_erase.mpr ⟨hne,List.mem_toFinset.mpr ha⟩
  have hRow := degree_gate_ordered_pair_children (a,b) p he
  change p.edges.toFinset.erase e =
    {canonicalEdge a (degreeGateThird e p),canonicalEdge b (degreeGateThird e p)} at hRow
  rw [hRow] at hChild
  rcases mem_insert.mp hChild with h|h
  · rcases degree_gate_canonical_pair_cases a c a (degreeGateThird e p) h with ⟨_,h⟩|⟨_,h⟩
    · exact h.symm
    · exact False.elim (hac h.symm)
  · have h := mem_singleton.mp h
    rcases degree_gate_canonical_pair_cases a c b (degreeGateThird e p) h with ⟨h,_⟩|⟨_,h⟩
    · exact False.elim (hab h)
    · exact False.elim (hbc h.symm)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
