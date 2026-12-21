module

public import TrueFourCycleForwardPositiveOld
public import BookJointSurvivalBirthTimeOrder
public import BookJointSurvivalCanonicalAssay
@[expose] public section

/-! Actual positive-extra recording. A paid step that reaches an
already-enrolled label is not a birth face even in the *completed*
transcript, since the only physical birth of that face would be in
its earlier history at a strictly smaller clock. Fresh marks keep
their exact native paired focus and exact physical ordinal. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer}

theorem forward_fresh_invocation_exact_position
    (P : Presentation O C g os) (seen : Finset ℕ)
    (pre tail : List (Action C O)) (c : C) (o : O)
    (hFresh : (visit P c o).third∉advance P seen pre) :
    ∃ j : Fin (firstIntroductions seen (timelineVisits P (pre++Action.invoke c o::tail))).length,
      j.val=(firstIntroductions seen (timelineVisits P pre)).length ∧
      (firstIntroductions seen (timelineVisits P (pre++Action.invoke c o::tail))).get j=visit P c o := by
  let front := firstIntroductions seen (timelineVisits P pre)
  let v := visit P c o
  let rest := firstIntroductions (insert v.third (seenAfter seen (timelineVisits P pre)))
    (timelineVisits P tail)
  have hn : v.third∉seenAfter seen (timelineVisits P pre) :=
    (advance_eq_seenAfter P seen pre) ▸ hFresh
  have hL : firstIntroductions seen (timelineVisits P (pre++Action.invoke c o::tail)) = front++v::rest := by
    simp only [timelineVisits_append,firstIntroductions_append,timelineVisits_invoke_cons,
      firstIntroductions,show (visit P c o).third∉seenAfter seen (timelineVisits P pre) from hn,
      if_false,front,v,rest]
  have hIn : front.length<(firstIntroductions seen (timelineVisits P (pre++Action.invoke c o::tail))).length := by
    rw [hL,List.length_append,List.length_cons]
    omega
  refine ⟨⟨front.length,hIn⟩,rfl,?_⟩
  have hOpt := congrArg (fun xs : List PivotVisit => xs[front.length]?) hL
  dsimp only at hOpt
  rw [List.getElem?_eq_getElem hIn,List.getElem?_append_right le_rfl,Nat.sub_self] at hOpt
  exact Option.some.inj hOpt

set_option maxHeartbeats 850000 in
theorem forward_positive_actual_record_dichotomy
    (P : Presentation O C g os) (k : ℕ) (jobs : List (ForwardPaidJob O C))
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1 < e.2)
    (seen : Finset ℕ) (seed : Finset Edge) (hSeed : seed⊆within seen g.toFinset)
    (hReady : ForwardJobsReady P seen jobs)
    (hEnabled : ∀ J∈jobs,enabled seed (P.kind J.offer)=true)
    (hTime : jobs.Pairwise (fun A B => A.get A.offer < B.get B.offer))
    (hCommon : ∀ A∈jobs,∀ B∈jobs,∀ p,P.kind p=P.kind B.offer → A.get p=B.get B.offer) :
    let full := forwardPaidCompilation P k jobs
    let hFull := forward_paid_compilation_chronology P k seen jobs hReady
    let L := hFull.birthLog P hHost hCanon hSeed
    ∀ i : Fin jobs.length,
      let J := jobs.get i
      let pre := forwardPaidCompilation P k (jobs.take i.val)
      ((visit P J.caller J.offer).third∈advance P seen pre ∧
        P.kind J.offer∈os ∧ L.asEnrollment.admitted (P.kind J.offer) ∧
        ¬L.asEnrollment.birthFace (P.kind J.offer)) ∨
      ((visit P J.caller J.offer).third∉advance P seen pre ∧
       ∃ j : Fin (firstIntroductions seen (timelineVisits P full)).length,
        (firstIntroductions seen (timelineVisits P full)).get j=visit P J.caller J.offer ∧
        j.val=(firstIntroductions seen (timelineVisits P pre)).length ∧
        L.resourceRank (L.bornEdge j false)=j.val+1 ∧
        L.pivot j∈(P.data J.caller).focus ∧
        (P.data (P.next J.offer)).focus={L.bornEdge j false,L.bornEdge j true} ∧
        (P.data (P.next J.offer)).parent=some (P.kind J.offer) ∧
        faceVerts (P.kind J.offer)=L.birthVertices j) := by
  classical
  intro full hFull L i J pre
  let B := jobs.take i.val
  let Q := jobs.drop (i.val+1)
  let tail := (timed J.get P.catalog P.next k (P.next J.offer) (J.get J.offer)).1++
    forwardPaidCompilation P k Q
  let pre' := pre++[Action.read J.caller J.offer]
  have hJobs : jobs=B++J::Q := by
    change jobs=jobs.take i.val++jobs.get i::jobs.drop (i.val+1)
    have hh := List.drop_eq_getElem_cons i.isLt
    change jobs.drop i.val=jobs.get i::jobs.drop (i.val+1) at hh
    rw [←hh,List.take_append_drop]
  have hSplit : full=pre++Action.read J.caller J.offer::Action.invoke J.caller J.offer::tail := by
    change forwardPaidCompilation P k jobs=_
    rw [hJobs,forward_paid_compilation_append]
    simp only [pre,tail,forwardPaidCompilation,List.flatMap_cons,forwardPaidBlock,List.cons_append]
    rfl
  have hInv : full=pre'++Action.invoke J.caller J.offer::tail := by
    simpa only [pre',List.append_assoc,List.cons_append,List.nil_append] using hSplit
  have hTotal : Chronology P seen full := hFull
  have hAt := (hInv ▸ hTotal : Chronology P seen _).at_invoke P
  have hCov : coversFocus (advance P seen pre) (P.data J.caller).focus := by
    simpa [pre'] using hAt.2
  have hIn : P.kind J.offer∈os := (P.sound _ _ hAt.1).1
  by_cases hOld : (visit P J.caller J.offer).third∈advance P seen pre
  · have hV : faceVerts (P.kind J.offer)⊆advance P seen pre := by
      rw [←(visit_spec P hAt.1).1,(visit P J.caller J.offer).verts]
      intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      have hP := hCov _ (visit_spec P hAt.1).2
      rcases hv with rfl|rfl|rfl
      · exact hOld
      · exact hP.1
      · exact hP.2
    have hFullLevel := hFull.birthLog_enrolled P hHost hCanon hSeed
    have hF : faceVerts (P.kind J.offer)⊆L.enrolled := by
      rw [hFullLevel]
      change _⊆advance P seen full
      rw [hSplit,advance_append]
      exact hV.trans (advance_extends P _ _)
    refine Or.inl ⟨hOld,hIn,⟨L.known_face_registered _ (hHost _ hIn) hF,
      hEnabled J (List.get_mem _ _)⟩,?_⟩
    intro hB
    obtain ⟨j,hj⟩ := L.birthFace_index hB
    have hLabel : L.label j∈advance P seen pre := by
      apply hV
      rw [hj]
      exact Finset.mem_insert_self _ _
    obtain ⟨early,late,a,b,hP,hLab,hPiv,_⟩ := hTotal.full_birth_before_at P hHost hSplit
      hCanon hSeed j hLabel
    have hPre : Chronology P seen pre := (hSplit ▸ hTotal :
      Chronology P seen (pre++Action.read J.caller J.offer::Action.invoke J.caller J.offer::tail)).prefix P
    have hPreCat := ((hP ▸ hPre : Chronology P seen (early++Action.invoke a b::late)).at_invoke P).1
    have heq : P.kind b=P.kind J.offer := by
      apply offer_eq_of_verts_eq
      rw [←(visit_spec P hPreCat).1,(visit P a b).verts,hLab,hPiv,hj]
    have hBefore : ∀ U∈B,U.get U.offer < J.get J.offer := forward_prefix_clock_lt jobs hTime i
    have hLater : ∀ U∈B,∀ o,P.kind o=P.kind J.offer → J.get J.offer≤U.get o :=
      fun U hu o he => (hCommon U (List.take_subset _ _ hu) J (List.get_mem _ _) o he).ge
    have hEarlier : Action.invoke a b∈pre := hP.symm ▸ List.mem_append_right _ List.mem_cons_self
    exact earlier_forward_blocks_no_invocation_of_future_type P k B _ _ hBefore hLater a b hEarlier heq
  · have hFresh : (visit P J.caller J.offer).third∉advance P seen pre' := by simpa [pre'] using hOld
    obtain ⟨j,hj,hGet⟩ := forward_fresh_invocation_exact_position P seen pre' tail J.caller J.offer hFresh
    have hEq := congrArg (fun A => firstIntroductions seen (timelineVisits P A)) hInv.symm
    let j' := Fin.cast (congrArg List.length hEq) j
    have hGet' : (firstIntroductions seen (timelineVisits P full)).get j'=visit P J.caller J.offer := by
      have hh := congrArg (fun A : List PivotVisit => A[j.val]?) hEq
      change _[j.val]?=_[j'.val]? at hh
      rw [List.getElem?_eq_getElem j.isLt,List.getElem?_eq_getElem j'.isLt] at hh
      change some ((firstIntroductions seen (timelineVisits P (pre'++Action.invoke J.caller J.offer::tail))).get j)=
        some ((firstIntroductions seen (timelineVisits P full)).get j') at hh
      exact (Option.some.inj hh).symm.trans hGet
    have hRank : L.resourceRank (L.bornEdge j' false)=j'.val+1 := by
      rw [L.resourceRank_born]
      exact ((hFull.invoked_legal P hHost).first_legal.rank_of_get j')
    have hPivot : L.pivot j'∈(P.data J.caller).focus := by
      have h := (visit_spec P hAt.1).2
      have hC := hCanon _ (List.mem_toFinset.mpr (P.focusInHost _ _ h))
      change (visit P J.caller J.offer).pivot false < (visit P J.caller J.offer).pivot true at hC
      change edge (((firstIntroductions seen (timelineVisits P full)).get j').pivot false)
        (((firstIntroductions seen (timelineVisits P full)).get j').pivot true)∈_
      rw [hGet',edge_of_le hC.le]
      exact h
    have hNativePair := forward_birth_record_is_native_pair P hHost hCanon seen seed hSeed full
      hFull J hAt.1 _ hCov hOld j' hGet' os.toFinset
    have hSpan : timelineVisits P pre'=timelineVisits P pre := by
      simp [pre',timelineVisits,invocations]
    refine Or.inr ⟨hOld,j',hGet',?_,hRank,hPivot,hNativePair.1,hNativePair.2.1,hNativePair.2.2.1⟩
    change j.val=_
    rw [hj,hSpan]

end
end JSP960.TrueFourCycle
