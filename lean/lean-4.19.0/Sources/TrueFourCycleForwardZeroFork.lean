module

public import TrueFourCycleForwardAllRecords
public import TrueFourCycleForwardSelectedCore
public import BookJointSurvivalBanPrune
@[expose] public section

/-! A completed zero-extra forward fork produces jointly disjoint eager
letter addresses for all genuine assays. Its selected ordinary resource
set is constructed from their actual birth ordinals. The private scans
cannot invoke an older retained type through a wrong parent, and cannot
invoke a younger retained child before its clock. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer}

theorem forward_prefix_birth_length_mono
    (P : Presentation O C g os) (k : ℕ) (seen : Finset ℕ)
    (jobs : List (ForwardPaidJob O C)) {i j : ℕ} (h : i≤j) :
    (firstIntroductions seen (timelineVisits P (forwardPaidCompilation P k (jobs.take i)))).length≤
    (firstIntroductions seen (timelineVisits P (forwardPaidCompilation P k (jobs.take j)))).length := by
  have hP := List.take_prefix i (jobs.take j)
  rw [List.take_take,Nat.min_eq_left h] at hP
  obtain ⟨zs,hz⟩ := hP
  rw [←hz,forward_paid_compilation_append,timelineVisits_append,firstIntroductions_append,List.length_append]
  omega

set_option maxHeartbeats 950000 in
theorem forward_zero_fork_closed_certificate
    (P : Presentation O C g os) (k : ℕ) (jobs : List (ForwardPaidJob O C))
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1 < e.2)
    (seen : Finset ℕ) (seed : Finset Edge) (hSeed : seed⊆within seen g.toFinset)
    (hReady : ForwardJobsReady P seen jobs)
    (hEnabled : ∀ T∈os,enabled seed T=true)
    (hTime : jobs.Pairwise (fun A B => A.get A.offer < B.get B.offer))
    (hCommon : ∀ A∈jobs,∀ B∈jobs,∀ p,P.kind p=P.kind B.offer → A.get p=B.get B.offer)
    (hFactor : ∀ J∈jobs,∃ prio : Offer→ℝ,J.get=prio ∘ P.kind)
    (hPrev : ∀ i : Fin jobs.length,∀ e∈(P.data (jobs.get i).caller).focus,
      e∈seed ∨ ∃ j : Fin jobs.length,j < i ∧ e∈faceEdges (P.kind (jobs.get j).offer))
    (hSlot : ∀ c o p,o∈P.catalog c → p∈P.catalog c → P.kind o=P.kind p → o=p)
    (offers : Finset Offer) (hOffer : ∀ T∈os,T∈offers)
    (hZero : extraSnapshot P seed seen (forwardPaidCompilation P k jobs)=∅) :
    let xs := fun i : Fin jobs.length =>
      let J := jobs.get i
      (timed J.get P.catalog P.next k (P.next J.offer) (J.get J.offer)).1
    (∀ i j c o d p,Action.read c o∈xs i → Action.read d p∈xs j → P.kind o=P.kind p →
      i=j ∧ o=p) ∧
    (∀ i j c o,Action.invoke c o∈xs i → P.kind o≠P.kind (jobs.get j).offer) := by
  classical
  intro xs
  let full := forwardPaidCompilation P k jobs
  let hFull := forward_paid_compilation_chronology P k seen jobs hReady
  let L := hFull.birthLog P hHost hCanon hSeed
  let R := forward_zero_job_records P k jobs hHost hCanon seen seed hSeed hReady hEnabled hTime
    hCommon offers hZero
  let pos := fun i => (R i).choose
  let F := fun i : Fin jobs.length => P.kind (jobs.get i).offer
  have hRecord (i : Fin jobs.length) := (R i).choose_spec
  have hTimeIJ {i j : Fin jobs.length} (h : i<j) :
      (jobs.get i).get (jobs.get i).offer < (jobs.get j).get (jobs.get j).offer :=
    (List.pairwise_iff_get.mp hTime) i j h
  have hFInj : Function.Injective F := by
    intro i j hEq
    rcases lt_trichotomy i j with h|h|h
    · have hv := hCommon (jobs.get i) (List.get_mem _ _) (jobs.get j) (List.get_mem _ _)
        (jobs.get i).offer hEq
      exact ((hTimeIJ h).ne hv).elim
    · exact h
    · have hv := hCommon (jobs.get j) (List.get_mem _ _) (jobs.get i) (List.get_mem _ _)
        (jobs.get j).offer hEq.symm
      exact ((hTimeIJ h).ne hv).elim
  have hFace (i : Fin jobs.length) : faceVerts (F i)=L.birthVertices (pos i) :=
    (hRecord i).2.2.2.2.2.2.1
  have hPosInj : Function.Injective pos := by
    intro i j hEq
    apply hFInj
    exact offer_eq_of_verts_eq ((hFace i).trans (hEq ▸ (hFace j).symm))
  have hPosMono : StrictMono pos := by
    intro i j h
    have hi := (hRecord i).1
    have hj := (hRecord j).1
    have hLe := forward_prefix_birth_length_mono P k seen jobs h.le
    change (pos i).val < (pos j).val
    apply lt_of_le_of_ne
    · exact le_trans (le_of_eq hi) (hLe.trans (le_of_eq hj.symm))
    · exact fun he => h.ne (hPosInj (Fin.ext he))
  let S := Finset.univ.image pos
  let K := L.seed∪L.selectedBirthResources S
  have hPosMem (i : Fin jobs.length) : pos i∈S :=
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hBorn (i : Fin jobs.length) (b : Bool) : L.bornEdge (pos i) b∈K :=
    selected_core_contains_born L S _ (hPosMem i) b
  have hGlob (i : Fin jobs.length) : faceEdges (F i)⊆K := by
    induction i using (measure (fun a : Fin jobs.length => a.val)).wf.induction with
    | h i ih =>
      have hp : L.pivot (pos i)∈K := by
        rcases hPrev i _ (hRecord i).2.2.2.1 with he|⟨j,hj,he⟩
        · exact Finset.mem_union_left _ he
        · exact ih j hj he
      intro e he
      rw [L.birthFace_edges (pos i) (hFace i)] at he
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl|rfl
      · exact hp
      · exact hBorn _ _
      · exact hBorn _ _
  have hParents : ∀ j∈S,L.pivot j∈K := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    apply hGlob i
    rw [L.birthFace_edges (pos i) (hFace i)]
    exact Finset.mem_insert_self _ _
  let core := L.asResourceForest.retain K
  have hCore : core=K := forward_selected_core_is_closed L S hParents
  have hRepair : L.repairMarks offers=∅ := by
    have h0 : L.extra=∅ := (hFull.extraSnapshot_eq P hHost hCanon hSeed).symm.trans hZero
    have he0 : L.asEnrollment.extra=∅ := h0
    simp [BirthLog.repairMarks,BirthLog.incidentBirthMarks,oneExtraContacts,multiExtraContacts,
      h0,he0,extraSupport]
  have hRMark : L.repairMarks offers⊆K := by simp [hRepair]
  have hMarkCore : L.repairMarks offers⊆core := by simp [hRepair]
  have hRoots : ∀ J∈jobs,(P.data J.caller).focus⊆core := by
    intro J hJ e he
    obtain ⟨i,hil,hi⟩ := List.mem_iff_getElem.mp hJ
    let j : Fin jobs.length := ⟨i,hil⟩
    change jobs.get j=J at hi
    subst J
    rw [hCore]
    rcases hPrev j e he with hz|⟨t,_,ht⟩
    · exact Finset.mem_union_left _ hz
    · exact hGlob t ht
  have hLocal := forward_completed_outside_context P k jobs hHost hCanon seen seed hSeed hReady
    hEnabled offers hOffer K hRMark hRoots
  let certified : (i : Fin jobs.length) →
      {A : ForkAssayEvidence P L offers core full //
        ∀ j : Fin jobs.length,∀ c o,Action.invoke c o∈A.block → P.kind o≠F j} := fun i => by
    let J := jobs.get i
    let root := P.next J.offer
    have hPair : (P.data root).focus={L.bornEdge (pos i) false,L.bornEdge (pos i) true} :=
      (hRecord i).2.2.2.2.1
    have hRootCore : (P.data root).focus⊆core := by
      rw [hCore,hPair]
      intro e he
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl
      · exact hBorn i false
      · exact hBorn i true
    have hNative : NativeFocus P L offers root := (hRecord i).2.2.2.2.2.2.2
    have hCov : coversFocus L.enrolled (P.data root).focus := by
      intro e he
      exact (Finset.mem_filter.mp (L.ordinaryWithin (hNative e he).1)).2
    have hCat := hLocal J (List.get_mem _ _)
    let pick : Fin _ → Fin jobs.length := fun a =>
      if ha : a∈S then (Finset.mem_image.mp ha).choose else i
    have hPick (a : Fin _) (ha : a∈S) : pos (pick a)=a := by
      unfold pick
      rw [dite_eq_left ha]
      exact (Finset.mem_image.mp ha).choose_spec.2
    let face : Fin _ → Offer := F ∘ pick
    have hFaceS (a : Fin _) (ha : a∈S) : faceVerts (face a)=L.birthVertices a := by
      change faceVerts (F (pick a))=_
      rw [hFace,hPick a ha]
    have hPickSelf : pick (pos i)=i := hPosInj (hPick _ (hPosMem i))
    have hRanks (a : Fin jobs.length) : L.rank (L.label (pos a))=(pos a).val+1 := by
      rw [←L.resourceRank_born (pos a) false]
      exact (hRecord a).2.2.1
    let prio := (hFactor J (List.get_mem _ _)).choose
    have hPrio : J.get=prio ∘ P.kind := (hFactor J (List.get_mem _ _)).choose_spec
    have hPrioEq (a : Fin jobs.length) : prio (F a)=(jobs.get a).get (jobs.get a).offer := by
      have h := hCommon J (List.get_mem _ _) (jobs.get a) (List.get_mem _ _) (jobs.get a).offer rfl
      rw [hPrio] at h
      exact h
    have hClock (a : Fin _) (ha : a∈S) (b : Fin _) (hb : b∈S)
        (hLt : L.rank (L.label a)<L.rank (L.label b)) : prio (face a)≤prio (face b) := by
      rw [←hPick a ha,←hPick b hb,hRanks,hRanks] at hLt
      have hI : pick a < pick b := hPosMono.lt_iff_lt.mp (Nat.lt_of_succ_lt_succ hLt)
      change prio (F (pick a))≤prio (F (pick b))
      rw [hPrioEq,hPrioEq]
      exact (hTimeIJ hI).le
    have hFuture := forward_selected_children_later P L S hParents root (pos i) (hPosMem i)
      hPair prio face hFaceS hClock
    change (timed J.get P.catalog P.next k root (J.get J.offer)).1⊆full ∧ _ at hCat
    have hCatP := hCat
    rw [hPrio] at hCatP
    have ht : (prio ∘ P.kind) J.offer=prio (face (pos i)) := by
      change prio (F i)=prio (F (pick (pos i)))
      rw [hPickSelf]
    have hFor := forward_assay_no_inward_retained_child_at_own_mark P L offers core hMarkCore
      (L.asResourceForest.retain_closed K) root prio ((prio ∘ P.kind) J.offer) k L.enrolled hCov
      hNative hCatP.2.1 hCatP.2.2.2 (fun T j hf hp hb => (ht.le.trans (hFuture T j hf hp hb)))
    have hTmp : (timed (prio ∘ P.kind) P.catalog P.next k root ((prio ∘ P.kind) J.offer)).1=
        (timed J.get P.catalog P.next k root (J.get J.offer)).1 := by rw [hPrio]
    have hMove := hTmp ▸ hFor.2.2
    refine ⟨ForkAssayEvidence.of_forward P L offers core hCat.1
      (timed_safe P J.get k root _ _ hCov)
      (timed_causal J.get _ _ _ _ _ ({root},∅) rfl)
      hRootCore hNative hMarkCore hCat.2.2.1 (hTmp ▸ hFor.1) (hTmp ▸ hFor.2.1) hMove
      _ (born_pair_rank_level P L (pos i) hPair) hSlot, ?_⟩
    intro j c o ho hBad
    obtain ⟨b,hb,_,hbf,hOff⟩ := hMove c o ho
    have hEq : b=pos j := L.birthVertices_injective
      (hb.symm.trans ((congrArg faceVerts hBad).trans (hFace j)))
    subst b
    have hC : L.bornEdge (pos j) false∈core := hCore.symm ▸ hBorn j false
    exact (hOff _ (hbf.symm ▸ Finset.mem_insert_self _ _)).2 hC
  let A : Fin jobs.length → ForkAssayEvidence P L offers core full := fun i => (certified i).val
  have hDis (i j : Fin jobs.length) (h : i≠j) :
      Disjoint (P.data (A i).root).focus (P.data (A j).root).focus := by
    change Disjoint (P.data (P.next (jobs.get i).offer)).focus
      (P.data (P.next (jobs.get j).offer)).focus
    rw [(hRecord i).2.2.2.2.1,(hRecord j).2.2.2.2.1]
    exact L.distinct_birth_pairs_disjoint (fun hEq => h (hPosInj hEq))
  have hE := fork_assays_eager_type_unique P L offers core hFull
    (hFull.birthLog_enrolled P hHost hCanon hSeed) hHost hEnabled hOffer hSlot A hDis
  exact ⟨hE,fun i j c o ho => (certified i).property j c o ho⟩

theorem forward_zero_fork_eager_ownership
    (P : Presentation O C g os) (k : ℕ) (jobs : List (ForwardPaidJob O C))
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1 < e.2)
    (seen : Finset ℕ) (seed : Finset Edge) (hSeed : seed⊆within seen g.toFinset)
    (hReady : ForwardJobsReady P seen jobs)
    (hEnabled : ∀ T∈os,enabled seed T=true)
    (hTime : jobs.Pairwise (fun A B => A.get A.offer < B.get B.offer))
    (hCommon : ∀ A∈jobs,∀ B∈jobs,∀ p,P.kind p=P.kind B.offer → A.get p=B.get B.offer)
    (hFactor : ∀ J∈jobs,∃ prio : Offer→ℝ,J.get=prio ∘ P.kind)
    (hPrev : ∀ i : Fin jobs.length,∀ e∈(P.data (jobs.get i).caller).focus,
      e∈seed ∨ ∃ j : Fin jobs.length,j < i ∧ e∈faceEdges (P.kind (jobs.get j).offer))
    (hSlot : ∀ c o p,o∈P.catalog c → p∈P.catalog c → P.kind o=P.kind p → o=p)
    (offers : Finset Offer) (hOffer : ∀ T∈os,T∈offers)
    (hZero : extraSnapshot P seed seen (forwardPaidCompilation P k jobs)=∅) :
    let xs := fun i : Fin jobs.length =>
      let J := jobs.get i
      (timed J.get P.catalog P.next k (P.next J.offer) (J.get J.offer)).1
    ∀ i j c o d p,Action.read c o∈xs i → Action.read d p∈xs j → P.kind o=P.kind p →
      i=j ∧ o=p :=
  (forward_zero_fork_closed_certificate P k jobs hHost hCanon seen seed hSeed
    hReady hEnabled hTime hCommon hFactor hPrev hSlot offers hOffer hZero).1

end
end JSP960.TrueFourCycle
