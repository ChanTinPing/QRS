module

public import RemovalTerminalLawEarlyTrackingBFLRoleChronologicalBudget
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity

/-- The inherited edge already belongs to the full previous ladder.
Conditioning on that whole embedding gives the same prefix fibre on
both sides; only one new slot has to be counted. -/
theorem bflRole_all_inherited_quantitative
    (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t) (c : LadderLetter)
    (hc : ladderStep s c=some t)
    {N : ℕ} (a b : Fin N) (g : Graph) (T : Finset Offer)
    (dLo dHi cLo cHi B : ℕ) (hB : s.last+2≤B)
    (H : BFLForwardHostBounds (N:=N) g dLo dHi cLo cHi)
    (p η κ r : ℝ) (hp : 0≤p) (hη : 0≤η) (hη₁ : η≤1) (hr : 0≤r)
    (hLd : (1-η)*((N:ℝ)*p)≤((dLo-B:ℕ):ℝ))
    (hLc : (1-η)*((N:ℝ)*p^2)≤((cLo-B:ℕ):ℝ))
    (hUd : (dHi:ℝ)≤(1+η)*((N:ℝ)*p))
    (hUc : (cHi:ℝ)≤(1+η)*((N:ℝ)*p^2))
    (hK : ∀ e∈g,|((trackingWedges T g e).card:ℝ)-κ|≤r)
    (hA : (bflRootedCopies s hs.1 N a b g:ℝ)≤2*bflTemplateScale N p s) :
    let q := (N:ℝ)*p^c.edgeCount
    let X := (bflRootedCopies t ht.1 N a b g:ℝ)-q*(bflRootedCopies s hs.1 N a b g:ℝ)
    ∀ ed∈s.edges,
    |(bflRoleNumerator t ht.1 N a b T g ed-q*bflRoleNumerator s hs.1 N a b T g ed)-κ*X|
      ≤ 20*r*η*bflTemplateScale N p t := by
  dsimp only
  intro ed he
  have h := bflRole_inherited_chronological_quantitative s s t hs hs ht [] c rfl hc
    a b g T ed he dLo dHi cLo cHi B (by simpa using hB) H p η κ r (4*η)
    hp hη hη₁ hr (by norm_num) (by norm_num; positivity)
    hLd hLc hUd hUc hK hA
  dsimp only at h
  refine h.trans_eq ?_
  ring

end JSP960.RemovalTerminalLaw
