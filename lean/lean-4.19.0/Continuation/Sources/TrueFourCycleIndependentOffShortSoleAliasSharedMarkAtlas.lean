module

public import TrueFourCycleIndependentOffShortActualFixedRelease
public import TrueFourCycleIndependentOffShortSoleAliasActualTipSum
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Sole alias switch input on the actual native atlas. One fixed
physical third label outside the entire positive support gives
freshness for both arms, because both marks have the same physical
offer (no second tip or second independent clock). -/
theorem off_short_shared_mark_atlas_of_sole_painted_fork
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (t u : Offer) (ht : t∈S.roster) (hu : u∈S.roster)
    (x b c z : ℕ) :
    let L := degreeGateAncestralBirths S hs (degreeGateBirthParent t) (S.live t ht).1
    let R := degreeGateAncestralBirths S hs (degreeGateBirthParent u) (S.live u hu).1
    let U := degreeGateEdgeVertices (degreeGatePositiveSupport (L.toFinset∪R.toFinset))
    x∈U → x≠b → x≠c → OffFreshSolePair S.φ (↑U : Set ℕ) b c →
    z∉S.φ '' (↑U : Set ℕ) →
    degreeGateBirthParent t=canonicalEdge x b → degreeGateBirthParent u=canonicalEdge x c →
    S.φ x∈faceVerts (S.physical t) → S.φ b∈faceVerts (S.physical t) →
    z∈faceVerts (S.physical t) → S.φ x≠S.φ b → z≠S.φ x → z≠S.φ b →
    OffFreshAtlasGeometry S hs t u ht hu := by
  intro L R U hx hxb hxc hPair hTip ht' hu' hX hY hZ hXY hZX hZY
  refine ⟨x,b,c,z,hx,hxb,hxc,hPair,hTip,ht',hu',?_⟩
  exact faceEdges_eq_of_three hX hY hZ hXY hZX.symm hZY.symm

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
