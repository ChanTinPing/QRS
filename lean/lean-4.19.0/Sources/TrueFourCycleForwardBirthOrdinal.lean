module

public import TrueFourCycleForwardNovelBirth
public import BookJointSurvivalCappedSupport
@[expose] public section

/-! Select the physical birth ordinal of the actual paid forward mark.
Its ordinal is fixed by the preceding compiled history, not chosen by
a later off-path probe. The no-extra condition is applicable to a whole
completed history because the genuine extra snapshot is monotone. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer}

theorem actual_paid_mark_birth_ordinal_under_zero_extra
    (P : Presentation O C g os) (k : ℕ)
    (priorJobs : List (ForwardPaidJob O C)) (J : ForwardPaidJob O C)
    (tail : List (Action C O)) (seen : Finset ℕ) (seed : Finset Edge)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1 < e.2)
    (hSeed : seed⊆within seen g.toFinset)
    (hReady : ForwardJobsReady P seen priorJobs)
    (hBefore : ∀ job∈priorJobs,job.get job.offer < J.get J.offer)
    (hLater : ∀ job∈priorJobs,∀ o,P.kind o=P.kind J.offer → J.get J.offer≤job.get o)
    (hEnabled : enabled seed (P.kind J.offer)=true) :
    let pre := forwardPaidCompilation P k priorJobs
    let full := pre++forwardPaidBlock P k J++tail
    Chronology P seen full →
    extraSnapshot P seed seen full=∅ →
    ∃ j : Fin (firstIntroductions seen (timelineVisits P full)).length,
      j.val=(firstIntroductions seen (timelineVisits P pre)).length ∧
        (firstIntroductions seen (timelineVisits P full)).get j=visit P J.caller J.offer := by
  intro pre full hFull hZero
  let oneRead := Action.read J.caller J.offer
  let mark := Action.invoke J.caller J.offer
  let rest := (timed J.get P.catalog P.next k (P.next J.offer) (J.get J.offer)).1++tail
  have hFullEq : full=pre++oneRead::mark::rest := by
    simp [full,forwardPaidBlock,List.append_assoc,oneRead,mark,rest]
  have hChrono : Chronology P seen (pre++oneRead::mark::rest) := hFullEq ▸ hFull
  have hParts : full=(pre++[oneRead])++mark::rest := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hFullEq
  have hAt := (hParts ▸ hFull : Chronology P seen ((pre++[oneRead])++mark::rest)).at_invoke P
  have hKnown : coversFocus (advance P seen pre) (P.data J.caller).focus := by
    simpa [oneRead] using hAt.2
  have hFresh : (visit P J.caller J.offer).third∉advance P seen pre := by
    intro h
    obtain ⟨e,_,he⟩ := already_opened_forward_label_forces_actual_extra P k priorJobs
      J.caller J.offer (J.get J.offer) seen seed hHost hCanon hSeed hReady hBefore hLater
      hAt.1 hKnown hEnabled h
    have hAll := extraSnapshot_monotone_append P hHost hChrono hCanon hSeed he
    rw [←hFullEq,hZero] at hAll
    exact Finset.not_mem_empty _ hAll
  let beforeMark := pre++[oneRead]
  have hTb : (visit P J.caller J.offer).third∉advance P seen beforeMark := by
    simpa [beforeMark,oneRead] using hFresh
  have hB := firstIntroductions_fresh_suffix P seen beforeMark J.caller J.offer hTb
  have hPre : timelineVisits P beforeMark = timelineVisits P pre := by
    unfold beforeMark
    rw [timelineVisits_append]
    change timelineVisits P pre ++ [] = _
    exact List.append_nil _
  rw [hPre] at hB
  let b := firstIntroductions seen (timelineVisits P pre)
  have hWhole : full=(beforeMark++[mark])++rest := by
    simpa only [beforeMark,List.append_assoc,List.cons_append,List.nil_append] using hParts
  have hExt : ∃ after, firstIntroductions seen (timelineVisits P full)=
      b++(visit P J.caller J.offer)::after := by
    rw [hWhole,timelineVisits_append,firstIntroductions_append]
    have hBirth : firstIntroductions seen (timelineVisits P (beforeMark++[mark])) =
        b++[visit P J.caller J.offer] := hB
    rw [hBirth]
    refine ⟨firstIntroductions (seenAfter seen (timelineVisits P (beforeMark++[mark])))
      (timelineVisits P rest), ?_⟩
    rw [List.append_assoc]
    rfl
  obtain ⟨after,ha⟩ := hExt
  have hlt : b.length<(firstIntroductions seen (timelineVisits P full)).length := by
    rw [ha,List.length_append,List.length_cons]
    omega
  refine ⟨⟨b.length,hlt⟩,rfl,?_⟩
  have hGet := congrArg (fun zs : List PivotVisit => zs[b.length]?) ha
  dsimp only at hGet
  rw [List.getElem?_eq_getElem hlt,List.getElem?_append_right le_rfl,Nat.sub_self] at hGet
  exact Option.some.inj hGet

end
end JSP960.TrueFourCycle

