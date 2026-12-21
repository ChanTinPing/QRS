module

public import TrueFourCycleIndependentOffFreshActualFormalPaintedRaw
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

private theorem off_fresh_offer_endpoints_ne (t : Offer) (x y : ℕ)
    (h : canonicalEdge x y∈t.edges) : x≠y := by
  intro hEq
  subst y
  simp only [canonicalEdge,min_self,max_self,Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at h
  have ha := t.ab
  have hb := t.bc
  rcases h with h|h|h
  all_goals
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    omega

/-- An actual positive formal birth with incident retained anchor
projects to a genuine frozen-host link step. All three edges come
from this single actual live face. -/
theorem off_fresh_formal_birth_projects_link
    (S : DegreeGateCoverChart) (G : Graph) (T : Finset Offer)
    (hTyped : degreeGateTyped S T) (hLive : ∀ τ∈T, Eligible G τ)
    (t : Offer) (ht : t∈S.roster) (a b : ℕ)
    (hP : degreeGateBirthParent t=(a,b) ∨ degreeGateBirthParent t=(b,a)) :
    offFreshPhysicalLink G (S.φ a) (S.φ b) (S.φ t.c) := by
  have hLift (e : Edge) (he : e∈t.edges) :
      degreeGatePaintEdge S.φ e∈(S.physical t).edges := by
    apply List.mem_toFinset.mp
    rw [←S.label t ht]
    exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he)
  have hParent := hLift (degreeGateBirthParent t) (by simp [degreeGateBirthParent,Offer.edges])
  have hA := hLift (t.a,t.c) (by simp [Offer.edges])
  have hB := hLift (t.b,t.c) (by simp [Offer.edges])
  have hMembership :
      canonicalEdge (S.φ a) (S.φ b)∈(S.physical t).edges ∧
      canonicalEdge (S.φ a) (S.φ t.c)∈(S.physical t).edges ∧
      canonicalEdge (S.φ b) (S.φ t.c)∈(S.physical t).edges := by
    rcases hP with hP|hP
    · have hA' : t.a=a := congrArg Prod.fst hP
      have hB' : t.b=b := congrArg Prod.snd hP
      simpa [degreeGatePaintEdge,degreeGateBirthParent,canonicalEdge,hA',hB']
        using And.intro hParent (And.intro hA hB)
    · have hA' : t.a=b := congrArg Prod.fst hP
      have hB' : t.b=a := congrArg Prod.snd hP
      simpa [degreeGatePaintEdge,degreeGateBirthParent,canonicalEdge,hA',hB',min_comm,max_comm]
        using And.intro hParent (And.intro hB hA)
  obtain ⟨hab,haz,hbz⟩ := hMembership
  have hEl := eligible_iff_edges.mp (hLive (S.physical t) (hTyped t ht))
  exact ⟨off_fresh_offer_endpoints_ne _ _ _ hbz,
    (off_fresh_offer_endpoints_ne _ _ _ hab).symm,
    (off_fresh_offer_endpoints_ne _ _ _ haz).symm,
    List.mem_toFinset.mpr (hEl _ hab),List.mem_toFinset.mpr (hEl _ haz),
    List.mem_toFinset.mpr (hEl _ hbz)⟩

#print axioms off_fresh_formal_birth_projects_link
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
