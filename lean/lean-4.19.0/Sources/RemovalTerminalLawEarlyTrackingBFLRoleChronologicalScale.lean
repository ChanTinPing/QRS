module

public import RemovalTerminalLawEarlyTrackingBFLRoleSideScale
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess

/-- A genuine chronological forward box has exactly the parent-normalized
scale: neither an extra factor for the roots nor an edge-density correction
is needed. -/
theorem bflRole_chronological_scale_factor
    (s t : LadderState) (hs : LadderGood s)
    (w : List LadderLetter) (hr : ladderRun s w=some t) (N p : ℝ) :
    bflTemplateScale N p s * (N^w.length*p^(w.map LadderLetter.edgeCount).sum)=
      bflTemplateScale N p t := by
  have h := ladderRun_good_count _ _ _ hs hr
  have hL : t.last-1=(s.last-1)+w.length := by have H := hs.1; omega
  have hE := h.2.2
  change N^(s.last-1)*p^s.edges.card*(N^w.length*p^(w.map LadderLetter.edgeCount).sum)
    =N^(t.last-1)*p^t.edges.card
  rw [hL,hE,pow_add,pow_add]
  ring

end JSP960.RemovalTerminalLaw
