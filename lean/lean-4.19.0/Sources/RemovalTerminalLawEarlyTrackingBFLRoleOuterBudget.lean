module

public import RemovalTerminalLawEarlyTrackingBFLRoleOuterLedger
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess

theorem bflRole_outer_terminal_relative (M : ℕ) (hM : 3≤M)
    (w : List LadderLetter) (s : LadderState) (hs : LadderGood s)
    (hw : BFLBoundedWord M w) (h : ladderRun emptyLadder w=some s)
    (hm : bflOuterMaximal M w) (y : ℕ) (hy : (y,s.last)∈s.edges)
    (hY : w[y-1]?≠some .escape)
    {N : ℕ} (a b : Fin N) (g : Graph) (T : Finset Offer)
    (hG : ∀ e∈g,e.1<e.2 ∧ e.2<N) (hnd : g.Nodup)
    (hMass : degree g a.val+degree g b.val<g.toFinset.card)
    (r C η : ℝ) (hr : 0≤r) (hC : 0≤C) (hη : 0≤η) (hη' : η≤1/2)
    (hrow : ∀ e∈g.toFinset,
      |((trackingWedges T g e).card:ℝ)-3*((liveProposals T g).card:ℝ)/(g.toFinset.card:ℝ)|≤r)
    (hBox : ∀ u∈bflOuterRolePool a b g,
      |(bflOuterRootedCopies s y N (bflOuterRoleAnchors y a b u) g:ℝ)-C|≤η*C) :
    let μ := 3*((liveProposals T g).card:ℝ)/(g.toFinset.card:ℝ)
    let W := (bflRootedCopies s hs.1 N a b g:ℝ)
    |bflRoleNumerator s hs.1 N a b T g (y,s.last)-μ*W|≤
        W*r*(2*η+((degree g a.val+degree g b.val:ℕ):ℝ)/(bflOuterRoleEdges a b g).card) := by
  have hL : ∀ u∈bflOuterRolePool a b g,
      (1-η)*C≤(bflOuterRootedCopies s y N (bflOuterRoleAnchors y a b u) g:ℝ) := by
    intro u hu
    linarith only [(abs_le.mp (hBox u hu)).1]
  have hPay : η*C≤2*η*((1-η)*C) := by
    have H := mul_le_mul_of_nonneg_right (show 1≤2*(1-η) by linarith only [hη'])
       (mul_nonneg hη hC)
    nlinarith only [H]
  exact bflRole_outer_terminal_from_box M hM w s hs hw h hm y hy hY a b g T
    hG hnd hMass r C ((1-η)*C) (η*C) (2*η) hr (mul_nonneg hη hC) (by positivity)
    hrow hBox hL hPay

end JSP960.RemovalTerminalLaw
