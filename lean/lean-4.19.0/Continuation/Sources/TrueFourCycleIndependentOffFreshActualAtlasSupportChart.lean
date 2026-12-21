module

public import TrueFourCycleIndependentOffFreshExactSupport
public import TrueFourCycleIndependentOffFreshNativeAtlasGeometry
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem off_fresh_actual_atlas_of_support_chart
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (t u : Offer) (ht : t∈S.roster) (hu : u∈S.roster)
    (J A B : Finset Offer) (a b c z : ℕ)
    (hSplit :
      (degreeGateAncestralBirths S hs (degreeGateBirthParent t) (S.live t ht).1).toFinset ∪
      (degreeGateAncestralBirths S hs (degreeGateBirthParent u) (S.live u hu).1).toFinset =
      J ∪ A ∪ B)
    (ha : a∈degreeGateBirthVertices (J∪A∪B))
    (hb : b∈degreeGateBirthVertices (J∪A∪B))
    (hc : c∈degreeGateBirthVertices (J∪A∪B))
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hPaint : S.φ b=S.φ c)
    (hInject : Set.InjOn S.φ ((↑(degreeGateBirthVertices (J∪A∪B)) : Set ℕ)\{c}))
    (hTip : z∉S.φ '' (↑(degreeGateBirthVertices (J∪A∪B)) : Set ℕ))
    (hLeft : degreeGateBirthParent t=canonicalEdge a b)
    (hRight : degreeGateBirthParent u=canonicalEdge a c)
    (hFace : (S.physical t).edges.toFinset =
      {canonicalEdge (S.φ a) (S.φ b),canonicalEdge (S.φ a) z,canonicalEdge (S.φ b) z}) :
    OffFreshAtlasGeometry S hs t u ht hu := by
  have hExact := off_fresh_actual_enrolled_support_exact S hs t u ht hu
  dsimp only at hExact
  rw [hSplit] at hExact
  dsimp only [OffFreshAtlasGeometry]
  rw [hSplit,hExact]
  exact ⟨a,b,c,z,ha,hab,hac,
    off_fresh_sole_pair_of_delete_inj hb hc hbc hPaint hInject,hTip,hLeft,hRight,hFace⟩

#print axioms off_fresh_actual_atlas_of_support_chart
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
