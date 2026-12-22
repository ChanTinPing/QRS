module

public import TrueFourCycleForwardNativeRoot
public import TrueFourCycleForwardOutsideContext
@[expose] public section

/-! Each paid forward job of a zero-extra completed history has its
actual physical birth and its paired native caller. The birth ordinal
is computed from the executed prefix, not from the raw global rank or
from an assumed correspondence of two clocks. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer}

theorem forward_paid_compilation_append (P : Presentation O C g os) (k : ℕ)
    (A B : List (ForwardPaidJob O C)) :
    forwardPaidCompilation P k (A++B)=forwardPaidCompilation P k A++forwardPaidCompilation P k B := by
  simp [forwardPaidCompilation,List.flatMap_append]

theorem forward_prefix_clock_lt (jobs : List (ForwardPaidJob O C))
    (hTime : jobs.Pairwise (fun A B => A.get A.offer < B.get B.offer))
    (i : Fin jobs.length) :
    ∀ U∈jobs.take i.val,U.get U.offer < (jobs.get i).get (jobs.get i).offer := by
  intro U hU
  obtain ⟨j,hjl,hj⟩ := List.mem_take_iff_getElem.mp hU
  have hLt : j < i.val := lt_of_lt_of_le hjl (min_le_left _ _)
  have hjobs : j < jobs.length := lt_of_lt_of_le hjl (min_le_right _ _)
  have hh := (List.pairwise_iff_get.mp hTime) ⟨j,hjobs⟩ i hLt
  change jobs.get ⟨j,hjobs⟩ = U at hj
  exact hj ▸ hh

theorem forward_ready_append_prefix (P : Presentation O C g os)
    (A B : List (ForwardPaidJob O C)) (seen : Finset ℕ)
    (h : ForwardJobsReady P seen (A++B)) : ForwardJobsReady P seen A := by
  induction A generalizing seen with
  | nil => trivial
  | cons J A ih => exact ⟨h.1,h.2.1,ih _ h.2.2⟩

theorem forward_zero_job_records_enabledMarks
    (P : Presentation O C g os) (k : ℕ) (jobs : List (ForwardPaidJob O C))
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1 < e.2)
    (seen : Finset ℕ) (seed : Finset Edge) (hSeed : seed⊆within seen g.toFinset)
    (hReady : ForwardJobsReady P seen jobs)
    (hEnabled : ∀ J∈jobs,enabled seed (P.kind J.offer)=true)
    (hTime : jobs.Pairwise (fun A B => A.get A.offer < B.get B.offer))
    (hCommon : ∀ A∈jobs,∀ B∈jobs,∀ p,P.kind p=P.kind B.offer → A.get p=B.get B.offer)
    (offers : Finset Offer) :
    let full := forwardPaidCompilation P k jobs
    let hFull := forward_paid_compilation_chronology P k seen jobs hReady
    let L := hFull.birthLog P hHost hCanon hSeed
    extraSnapshot P seed seen full=∅ →
    ∀ i : Fin jobs.length,
      let J := jobs.get i
      let pre := forwardPaidCompilation P k (jobs.take i.val)
      ∃ j : Fin (firstIntroductions seen (timelineVisits P full)).length,
        j.val=(firstIntroductions seen (timelineVisits P pre)).length ∧
        (firstIntroductions seen (timelineVisits P full)).get j=visit P J.caller J.offer ∧
        (L.asResourceForest.depth (L.bornEdge j false)=j.val+1) ∧
        L.pivot j∈(P.data J.caller).focus ∧
        (P.data (P.next J.offer)).focus={L.bornEdge j false,L.bornEdge j true} ∧
        (P.data (P.next J.offer)).parent=some (P.kind J.offer) ∧
        faceVerts (P.kind J.offer)=L.birthVertices j ∧
        NativeFocus P L offers (P.next J.offer) := by
  intro full hFull L hZero i J pre
  let B := jobs.take i.val
  let Q := jobs.drop (i.val+1)
  let tail := forwardPaidCompilation P k Q
  have hJobs : jobs=B++J::Q := by
    change jobs=jobs.take i.val++jobs.get i::jobs.drop (i.val+1)
    have hh := List.drop_eq_getElem_cons i.isLt
    change jobs.drop i.val=jobs.get i::jobs.drop (i.val+1) at hh
    rw [←hh,List.take_append_drop]
  have hSplit : full=pre++forwardPaidBlock P k J++tail := by
    change forwardPaidCompilation P k jobs=_ 
    rw [show pre=forwardPaidCompilation P k B from rfl,
      show tail=forwardPaidCompilation P k Q from rfl,hJobs,forward_paid_compilation_append]
    simp only [List.append_assoc]
    rfl
  have hBReady : ForwardJobsReady P seen B := by
    exact forward_ready_append_prefix P B (J::Q) seen (hJobs ▸ hReady)
  have hBefore : ∀ U∈B,U.get U.offer < J.get J.offer := forward_prefix_clock_lt jobs hTime i
  have hLater : ∀ U∈B,∀ o,P.kind o=P.kind J.offer → J.get J.offer≤U.get o :=
    fun U hu o he => (hCommon U (List.take_subset _ _ hu) J (List.get_mem _ _) o he).ge
  have hInv : full=(pre++[Action.read J.caller J.offer])++Action.invoke J.caller J.offer::
      ((timed J.get P.catalog P.next k (P.next J.offer) (J.get J.offer)).1++tail) := by
    simpa only [forwardPaidBlock,List.append_assoc,List.cons_append,List.nil_append] using hSplit
  have hFfull : Chronology P seen full := hFull
  have hAt := (hInv ▸ hFfull : Chronology P seen _).at_invoke P
  have hCov : coversFocus (advance P seen pre) (P.data J.caller).focus := by simpa using hAt.2
  have hEnable := hEnabled J (List.get_mem _ _)
  have hFresh : (visit P J.caller J.offer).third∉advance P seen pre := by
    intro hBad
    obtain ⟨e,_,he⟩ := already_opened_forward_label_forces_actual_extra P k B J.caller
      J.offer (J.get J.offer) seen seed hHost hCanon hSeed hBReady hBefore hLater hAt.1 hCov hEnable hBad
    have hChrono := (hSplit ▸ hFfull : Chronology P seen (pre++forwardPaidBlock P k J++tail))
    have hAll := extraSnapshot_monotone_append P hHost (by
      simpa [List.append_assoc,forwardPaidBlock] using hChrono :
        Chronology P seen (pre++Action.read J.caller J.offer::Action.invoke J.caller J.offer::
        ((timed J.get P.catalog P.next k (P.next J.offer) (J.get J.offer)).1++tail))) hCanon hSeed he
    have hInvRaw : full=pre++Action.read J.caller J.offer::Action.invoke J.caller J.offer::
        ((timed J.get P.catalog P.next k (P.next J.offer) (J.get J.offer)).1++tail) := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hInv
    rw [←hInvRaw,hZero] at hAll
    exact Finset.notMem_empty _ hAll
  have hBirth := actual_paid_mark_birth_ordinal_under_zero_extra P k B J tail seen seed hHost
    hCanon hSeed hBReady hBefore hLater hEnable (hSplit ▸ hFfull) (hSplit ▸ hZero)
  obtain ⟨j,hj,hGet⟩ := hBirth
  have hEqIdx : (firstIntroductions seen (timelineVisits P (pre++forwardPaidBlock P k J++tail))).length=
      (firstIntroductions seen (timelineVisits P full)).length := by rw [hSplit]
  let j' := Fin.cast hEqIdx j
  have hGet' : (firstIntroductions seen (timelineVisits P full)).get j'=visit P J.caller J.offer := by
    have hs : firstIntroductions seen (timelineVisits P (pre++forwardPaidBlock P k J++tail)) =
        firstIntroductions seen (timelineVisits P full) := by rw [hSplit]
    have hOpt := congrArg (fun ls : List PivotVisit => ls[j.val]?) hs
    change _[j.val]? = _[j'.val]? at hOpt
    rw [List.getElem?_eq_getElem j.isLt,List.getElem?_eq_getElem j'.isLt] at hOpt
    change some ((firstIntroductions seen (timelineVisits P (pre++forwardPaidBlock P k J++tail))).get j)=
      some ((firstIntroductions seen (timelineVisits P full)).get j') at hOpt
    exact (Option.some.inj hOpt).symm.trans hGet
  have hh := forward_birth_record_is_native_pair P hHost hCanon seen seed hSeed full hFull J
    hAt.1 _ hCov hFresh j' hGet' offers
  have hNo : L.extra=∅ := (hFull.extraSnapshot_eq P hHost hCanon hSeed).symm.trans hZero
  have hPivot : L.pivot j'∈(P.data J.caller).focus := by
    have h := (visit_spec P hAt.1).2
    have hc := hCanon _ (List.mem_toFinset.mpr (P.focusInHost _ _ h))
    change (visit P J.caller J.offer).pivot false < (visit P J.caller J.offer).pivot true at hc
    change edge (((firstIntroductions seen (timelineVisits P full)).get j').pivot false)
      (((firstIntroductions seen (timelineVisits P full)).get j').pivot true)∈_
    rw [hGet',edge_of_le hc.le]
    exact h
  have hRank : L.asResourceForest.depth (L.bornEdge j' false)=j'.val+1 := by
    change L.resourceRank (L.bornEdge j' false)=_
    exact (L.resourceRank_born j' false).trans
      ((hFull.invoked_legal P hHost).first_legal.rank_of_get j')
  exact ⟨j',hj,hGet',hRank,hPivot,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.2 hNo⟩

theorem forward_zero_job_records
    (P : Presentation O C g os) (k : ℕ) (jobs : List (ForwardPaidJob O C))
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1 < e.2)
    (seen : Finset ℕ) (seed : Finset Edge) (hSeed : seed⊆within seen g.toFinset)
    (hReady : ForwardJobsReady P seen jobs)
    (hEnabled : ∀ T∈os,enabled seed T=true)
    (hTime : jobs.Pairwise (fun A B => A.get A.offer < B.get B.offer))
    (hCommon : ∀ A∈jobs,∀ B∈jobs,∀ p,P.kind p=P.kind B.offer → A.get p=B.get B.offer)
    (offers : Finset Offer) :
    let full := forwardPaidCompilation P k jobs
    let hFull := forward_paid_compilation_chronology P k seen jobs hReady
    let L := hFull.birthLog P hHost hCanon hSeed
    extraSnapshot P seed seen full=∅ →
    ∀ i : Fin jobs.length,
      let J := jobs.get i
      let pre := forwardPaidCompilation P k (jobs.take i.val)
      ∃ j : Fin (firstIntroductions seen (timelineVisits P full)).length,
        j.val=(firstIntroductions seen (timelineVisits P pre)).length ∧
        (firstIntroductions seen (timelineVisits P full)).get j=visit P J.caller J.offer ∧
        (L.asResourceForest.depth (L.bornEdge j false)=j.val+1) ∧
        L.pivot j∈(P.data J.caller).focus ∧
        (P.data (P.next J.offer)).focus={L.bornEdge j false,L.bornEdge j true} ∧
        (P.data (P.next J.offer)).parent=some (P.kind J.offer) ∧
        faceVerts (P.kind J.offer)=L.birthVertices j ∧
        NativeFocus P L offers (P.next J.offer) := by
  intro full hF L h0
  apply forward_zero_job_records_enabledMarks P k jobs hHost hCanon seen seed hSeed hReady
    (fun J hJ => ?_) hTime hCommon offers h0
  obtain ⟨A,B,hL⟩ := List.append_of_mem hJ
  have hR : ForwardJobsReady P seen (A++J::B) := hL ▸ hReady
  have hCat : J.offer∈P.catalog J.caller := by
    suffices ∀ (A : List (ForwardPaidJob O C)) seen,
        ForwardJobsReady P seen (A++J::B) → J.offer∈P.catalog J.caller from this A seen hR
    intro A seen h
    induction A generalizing seen with
    | nil => exact h.1
    | cons U pre ih => exact ih _ h.2.2
  exact hEnabled _ (P.sound J.caller J.offer hCat).1

end
end JSP960.TrueFourCycle
