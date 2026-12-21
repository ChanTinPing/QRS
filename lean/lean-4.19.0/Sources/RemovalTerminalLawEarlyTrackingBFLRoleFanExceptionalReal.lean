module

public import RemovalTerminalLawEarlyTrackingBFLRoleFanData
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity

set_option maxHeartbeats 2200000 in
theorem bflRole_exceptional_terminal_fan_data
    (M : ℕ) (hM : 3≤M) (w f : List LadderLetter) (t : LadderState)
    (hw : BFLBoundedWord M w) (hRun : ladderRun emptyLadder w=some t)
    (hmax : ¬bflOuterMaximal M w)
    (hmark : 3≤f.length ∧ f[f.length-3]?=some .escape)
    (hFan : w++[.zero]=f++fanBlock f M) :
    ∃ (u : List LadderLetter) (v : LadderState),
      let k := M-3
      let P := exceptionalRoleProxy v
      let I := exceptionalRoleRoots v.last k
      let σ := exceptionalRoleTargetLabel v.last k
      w=u++[.escape,.one,.one,.one]++List.replicate k .zero ∧
      u.length+3=f.length ∧
      ladderRun emptyLadder u=some v ∧
      ladderRun v (.escape::.one::.one::.one::List.replicate k .zero)=some t ∧
      BFLSideRoleGeometry P t I σ ∧
      (v.last+1,P.last)∈P.edges ∧ v.last+2=P.last ∧ σ (v.last+1)=f.length ∧ σ P.last=t.last ∧
      BFLBoundedWord M (u++[.escape,.escape]) ∧
      BFLBoundedWord M (u++[.escape,.escape,.one]) ∧
      ladderRun emptyLadder (u++[.escape,.escape])=some P ∧
      (u++[LadderLetter.escape,.escape,.one]).length=w.length-M+2 ∧
      escapeCount (u++[.escape,.escape,.one])=escapeCount w+1 ∧ M≤w.length := by
  obtain ⟨u,hLu,hW,hChild,hProxy⟩ :=
    bflRole_fan_exceptional_proxies_tracked M hM w f hw hmax hmark hFan
  let k := M-3
  change w=u++[.escape,.one,.one,.one]++List.replicate k .zero at hW
  have hWRun := hW ▸ hRun
  obtain ⟨v,hv,hvL,htL,hGeo⟩ := bflRole_real_exceptional_fan_geometry u k t hWRun
  have hR : ladderRun v (.escape::.one::.one::.one::List.replicate k .zero)=some t := by
    have H : ladderRun emptyLadder (u++(.escape::.one::.one::.one::List.replicate k .zero))=some t := by
      simpa [List.append_assoc] using hWRun
    rwa [ladderRun_append,hv] at H
  have hL : w.length=u.length+4+k := by rw [hW]; simp; omega
  have hC : escapeCount w=escapeCount u+1 := by
    have hR' : w=u++[.escape,.one,.one]++(.one::List.replicate k .zero) := by
      simp [hW,List.append_assoc]
    rw [hR',escapeCount_append,escapeCount_append,bflRole_fan_no_escapes]
    simp [escapeCount]
  refine ⟨u,v,hW,hLu,hv,hR,hGeo t [] rfl,?_,rfl,?_,?_,
    hProxy,hChild,(bflRole_exceptional_proxies_run u v hv).1,?_,?_,by omega⟩
  · exact Finset.mem_insert_self ..
  · simp [exceptionalRoleTargetLabel]
    omega
  · simp [exceptionalRoleTargetLabel,exceptionalRoleProxy,ladderAppend]
    exact htL.symm
  · simp
    omega
  · rw [escapeCount_append,hC]
    simp [escapeCount]

end JSP960.RemovalTerminalLaw
