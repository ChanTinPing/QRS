module

public import RemovalTerminalLawEarlyTrackingBFLRoleFanData
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity

set_option maxHeartbeats 2400000 in
theorem bflRole_regular_terminal_fan_data
    (M : ℕ) (hM : 3≤M) (w f : List LadderLetter) (t : LadderState)
    (hw : BFLBoundedWord M w) (hRun : ladderRun emptyLadder w=some t)
    (hF : 0<f.length) (hmax : ¬bflOuterMaximal M w)
    (hmark : ¬(3≤f.length ∧ f[f.length-3]?=some .escape))
    (hFan : w++[.zero]=f++fanBlock f M)
    (hN : w[f.length-1]?≠some .escape) :
    ∃ (u : List LadderLetter) (c : LadderLetter) (v s : LadderState) (b : ℕ),
      let k := M-2
      let P := regularRoleProxy v
      let I := regularRoleRoots v.last k
      let σ := regularRoleTargetLabel v.last k
      w=u++[c,.one]++List.replicate k .zero ∧
      c≠.escape ∧ u.length+1=f.length ∧
      ladderRun emptyLadder u=some v ∧ ladderStep v c=some s ∧
      ladderRun emptyLadder (u++[c])=some s ∧
      2≤s.last ∧ b<s.last-1 ∧ s.other=some b ∧
      ladderRun s (.one::List.replicate k .zero)=some t ∧
      BFLSideRoleGeometry P t I σ ∧
      (v.last,P.last)∈P.edges ∧ v.last+1=P.last ∧ σ v.last=f.length ∧ σ P.last=t.last ∧
      BFLBoundedWord M (u++[.escape]) ∧ BFLBoundedWord M (u++[.escape,.one]) ∧
      ladderRun emptyLadder (u++[.escape])=some P ∧
      (u++[LadderLetter.escape,LadderLetter.one]).length=w.length-M+2 ∧
      escapeCount (u++[.escape,.one])=escapeCount w+1 ∧ M≤w.length := by
  obtain ⟨u,c,hLu,hc,hW,hChild,hProxy⟩ :=
    bflRole_fan_regular_proxies_tracked M hM w f hw hmax hF hmark hFan hN
  let k := M-2
  change w=u++[c,.one]++List.replicate k .zero at hW
  have hWRun := hW ▸ hRun
  obtain ⟨v,hv,hvL,htL,hGeo⟩ := bflRole_real_regular_fan_geometry u c k t hWRun
  have hGood := (ladderRun_good_count _ _ _ (by simp [LadderGood,emptyLadder]) hv).1
  have hR : ladderRun v (c::.one::List.replicate k .zero)=some t := by
    have H : ladderRun emptyLadder (u++(c::.one::List.replicate k .zero))=some t := by
      simpa [List.append_assoc] using hWRun
    rwa [ladderRun_append,hv] at H
  cases hStep : ladderStep v c with
  | none => simp [ladderRun,hStep] at hR
  | some s =>
    have hs : ladderRun s (.one::List.replicate k .zero)=some t := by simpa [ladderRun,hStep] using hR
    have hS : ladderRun emptyLadder (u++[c])=some s := by rw [ladderRun_append,hv]; simp [ladderRun,hStep]
    obtain ⟨hsL,b,hb,hBo⟩ := bflRole_non_escape_step_older v s hGood c hc hStep
    have hL : w.length=u.length+2+k := by rw [hW]; simp; omega
    have hC : escapeCount w=escapeCount u := by
      have hT : w=u++[c]++(.one::List.replicate k .zero) := by simp [hW,List.append_assoc]
      rw [hT,escapeCount_append,escapeCount_append,bflRole_fan_no_escapes]
      cases c <;> simp_all [escapeCount]
    refine ⟨u,c,v,s,b,hW,hc,hLu,hv,hStep,hS,by omega,hb,hBo,hs,hGeo t [] rfl,
      ?_,rfl,?_,?_,hProxy,hChild,(bflRole_regular_proxies_run u v hv).1,?_,?_,by omega⟩
    · exact Finset.mem_insert_self ..
    · simpa [regularRoleTargetLabel] using hvL.trans hLu
    · simp [regularRoleTargetLabel,regularRoleProxy,ladderAppend]
      omega
    · simp
      omega
    · rw [escapeCount_append,hC]
      simp [escapeCount]

end JSP960.RemovalTerminalLaw
