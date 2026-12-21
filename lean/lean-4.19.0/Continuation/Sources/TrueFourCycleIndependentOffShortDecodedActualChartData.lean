module

public import TrueFourCycleIndependentOffShortDecodedFootprintData
public import TrueFourCycleIndependentOffShortCanonicalVertices
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def offShortFormalPairSupport (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (t u : Offer) (ht : t∈C.roster) (hu : u∈C.roster) : Finset ℕ :=
  degreeGateEdgeVertices (degreeGatePositiveSupport
    ((degreeGateAncestralBirths C hs (degreeGateBirthParent t) (C.live t ht).1).toFinset ∪
     (degreeGateAncestralBirths C hs (degreeGateBirthParent u) (C.live u hu).1).toFinset))

/-- Use the literal selected charts, in both scopes, to supply the
canonical counts and paints of the backwards decoder. -/
theorem off_short_decoded_actual_chart_data {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ)
    (hSort : ∀ e : CutEdge G,e.val.1≤e.val.2)
    (e : CutEdge G) (P W V : DegreeGateWord)
    (hP : degreeGateAllowedWord T e.val none P)
    (hW : W≠[]) (hAW : degreeGateAllowedWord T (degreeGateWordEnd e.val P) none W)
    (C D : DegreeGateCoverChart) (hC : DegreeGateTreeChart C) (hD : DegreeGateTreeChart D)
    (hUC : degreeGateUniqueBirthTop C) (hUD : degreeGateUniqueBirthTop D)
    (hTC : degreeGateTyped C T) (hTD : degreeGateTyped D T)
    (t u x y : Offer) (ht : t∈C.roster) (hu : u∈C.roster)
    (hx : x∈D.roster) (hy : y∈D.roster)
    (hRootC : degreeGatePaintEdge C.φ (0,1)=e.val)
    (hRootD : degreeGatePaintEdge D.φ (0,1)=degreeGateWordEnd e.val P)
    (hCW : degreeGateResourceAddress C hC (degreeGateBirthParent t) (C.live t ht).1=P++W)
    (hCV : degreeGateResourceAddress C hC (degreeGateBirthParent u) (C.live u hu).1=P++V)
    (hDW : degreeGateResourceAddress D hD (degreeGateBirthParent x) (D.live x hx).1=W)
    (hDV : degreeGateResourceAddress D hD (degreeGateBirthParent y) (D.live y hy).1=V)
    (hCutC : ∀ i,DegreeGateSharedIndex (P++W) (P++V) i↔i<P.length+1)
    (hCutD : ∀ i,DegreeGateSharedIndex W V i↔i<1) :
    ∃ Q : OffShortNativeFootprintData G T,
      Q.full=offShortFormalPairSupport C hC t u ht hu ∧
      Q.local=offShortFormalPairSupport D hD x y hx hy ∧
      Q.fullPaint=C.φ ∧ Q.localPaint=D.φ ∧
      Q.back.length=P.length ∧ Q.start.1.val=degreeGateWordEnd e.val P ∧
      offFreshActualBackwardLegal hw Q.start Q.back := by
  have hFC := off_native_pair_formal_vertices_card C hC hUC T hTC
    (degreeGateBirthParent t) (degreeGateBirthParent u) (C.live t ht).1 (C.live u hu).1 (P.length+1)
  have hFD := off_native_pair_formal_vertices_card D hD hUD T hTD
    (degreeGateBirthParent x) (degreeGateBirthParent y) (D.live x hx).1 (D.live y hy).1 1
  dsimp only at hFC hFD
  rw [hCW,hCV] at hFC
  rw [hDW,hDV] at hFD
  have hPC := off_short_native_pair_painted_footprint C hC T hTC t u ht hu
  have hPD := off_short_native_pair_painted_footprint D hD T hTD x y hx hy
  dsimp only at hPC hPD
  rw [hCW,hCV,hRootC] at hPC
  rw [hDW,hDV,hRootD] at hPD
  exact off_short_decoded_footprint_data hw hSort e P W V hP hW hAW
    (offShortFormalPairSupport C hC t u ht hu) (offShortFormalPairSupport D hD x y hx hy)
    C.φ D.φ (hFC hCutC) (hFD hCutD) hPC hPD

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
