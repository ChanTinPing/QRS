module

public import RemovalTerminalLawEarlyTrackingBFLRoleChronologicalScale
public import RemovalTerminalLawEarlyTrackingBFLRoleInitialRelative
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity

theorem bflRole_initial_proxy_scale
    (v t : LadderState) (hv : LadderGood v) (w : List LadderLetter)
    (h : ladderRun (bflRole_initialSeed v) w=some t) (N p : ℝ) :
    bflTemplateScale N p (regularRoleProxy v) * bflSuffixScale N p (.one::w)=
      bflTemplateScale N p t := by
  have hS : ladderStep (regularRoleProxy v) .one=some (bflRole_initialSeed v) := by
    simp [ladderStep,regularRoleProxy,bflRole_initialSeed,ladderAppend]
  have hR : ladderRun (regularRoleProxy v) (.one::w)=some t := by simpa [ladderRun,hS] using h
  exact bflRole_chronological_scale_factor _ _ (regularRoleProxy_good v hv) _ hR _ _

end JSP960.RemovalTerminalLaw
