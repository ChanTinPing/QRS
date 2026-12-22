module

public import TrueFourCycleForwardPositiveNative
public import TrueFourCycleForwardPositiveRecords
public import TrueFourCycleForwardPositiveBase
@[expose] public section

/-! Keep all but a bounded number of genuine paid forward tests.
The dropped set is the union of nonfresh marks, roots touching direct
repair marks, and roots owning a repair entrance. No repaired path
length enters the count. Surviving scans keep their original clock
world and can later be pruned by the fixed named active types. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {O C R : Type*} {g : Graph} {os : List Offer}

theorem forward_ready_catalogue (P : Presentation O C g os) (seen : Finset ℕ)
    (jobs : List (ForwardPaidJob O C)) (h : ForwardJobsReady P seen jobs) :
    ∀ J∈jobs,J.offer∈P.catalog J.caller := by
  induction jobs generalizing seen with
  | nil => simp
  | cons J jobs ih =>
    intro U hU
    rcases List.mem_cons.mp hU with rfl|hU
    · exact h.1
    · exact ih _ h.2.2 U hU

set_option maxHeartbeats 1900000 in
theorem true_bounded_extra_forward_paid_geometry
    (P : Presentation O C g os) (k : ℕ) (jobs : List (ForwardPaidJob O C))
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1 < e.2)
    (seen : Finset ℕ) (seed : Finset Edge) (hSeed : seed⊆within seen g.toFinset)
    (hReady : ForwardJobsReady P seen jobs)
    (hEnabled : ∀ J∈jobs,enabled seed (P.kind J.offer)=true)
    (hTime : jobs.Pairwise (fun A B => A.get A.offer < B.get B.offer))
    (hCommon : ∀ A∈jobs,∀ B∈jobs,∀ p,P.kind p=P.kind B.offer → A.get p=B.get B.offer)
    (hPast : ∀ i : Fin jobs.length,∀ e∈(P.data (jobs.get i).caller).focus,
      e∈seed ∨ ∃ j : Fin jobs.length,j < i ∧ e∈faceEdges (P.kind (jobs.get j).offer))
    (hDisabled : ∀ T∈os,enabled seed T=false → faceEdges T⊆seed)
    (hSlot : ∀ c o p,o∈P.catalog c → p∈P.catalog c → P.kind o=P.kind p → o=p)
    (a : ℕ) (hSparse : ∀ U,(within U seed).card≤a*U.card)
    (G : Finset Edge × Finset Edge) (raw : List R)
    (mark : R→SharedDeleteMark Edge) (ty : R→Offer)
    (hSame : ∀ r∈raw,(mark r).faces=faceEdges (ty r))
    (hActual : ∀ i : Fin jobs.length,∃ r∈activeTaggedDeleteTrace mark G raw,ty r=P.kind (jobs.get i).offer) :
    let block := fun i : Fin jobs.length =>
      let J := jobs.get i
      (timed J.get P.catalog P.next k (P.next J.offer) (J.get J.offer)).1
    ∃ skip : Finset (Fin jobs.length),
      skip.card≤(4*a+26)*(extraSnapshot P seed seen (forwardPaidCompilation P k jobs)).card ∧
      (∀ i,i∉skip → ∀ c o,Action.read c o∈block i → enabled seed (P.kind o)=true) ∧
      (∀ i,i∉skip → ∀ j c o,Action.invoke c o∈block i → P.kind o≠P.kind (jobs.get j).offer) ∧
      (∀ i,i∉skip → ∀ j,j∉skip → ∀ c o d p,Action.read c o∈block i → Action.read d p∈block j →
        P.kind o=P.kind p → i=j ∧ o=p) := by
  classical
  intro block
  let full := forwardPaidCompilation P k jobs
  let H := forward_paid_compilation_chronology P k seen jobs hReady
  let L := H.birthLog P hHost hCanon hSeed
  let offers := os.toFinset
  let old := forwardOldJobs P k seen jobs
  let f (i : Fin jobs.length) := P.kind (jobs.get i).offer
  let root (i : Fin jobs.length) := P.next (jobs.get i).offer
  let focus (i : Fin jobs.length) := (P.data (root i)).focus
  let ord := firstIntroductions seen (timelineVisits P full)
  let oldDec := forward_positive_actual_record_dichotomy P k jobs hHost hCanon seen seed hSeed
    hReady hEnabled hTime hCommon
  have hOld (i : Fin jobs.length) (hi : i∈old) :
      f i∈offers ∧ L.asEnrollment.admitted (f i) ∧ ¬L.asEnrollment.birthFace (f i) := by
    rcases oldDec i with h|h
    · exact ⟨List.mem_toFinset.mpr h.2.1,h.2.2⟩
    · exact (h.1 (Finset.mem_filter.mp hi).2).elim
  have hFresh (i : Fin jobs.length) (hi : i∉old) :
      ∃ j : Fin ord.length,
        ord.get j=visit P (jobs.get i).caller (jobs.get i).offer ∧
        j.val=(firstIntroductions seen (timelineVisits P (forwardPaidCompilation P k (jobs.take i.val)))).length ∧
        L.resourceRank (L.bornEdge j false)=j.val+1 ∧
        L.pivot j∈(P.data (jobs.get i).caller).focus ∧
        focus i={L.bornEdge j false,L.bornEdge j true} ∧
        (P.data (root i)).parent=some (f i) ∧ faceVerts (f i)=L.birthVertices j := by
    rcases oldDec i with h|h
    · exact (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1⟩)).elim
    · exact h.2
  let pos (i : Fin jobs.length) : Option (Fin ord.length) :=
    if hi : i∉old then some (hFresh i hi).choose else none
  have hPos (i : Fin jobs.length) (hi : i∉old) : pos i=some ((hFresh i hi).choose) := dite_eq_left hi
  have hAt (i : Fin jobs.length) (j : Fin ord.length) (he : pos i=some j) :
      ord.get j=visit P (jobs.get i).caller (jobs.get i).offer ∧
      j.val=(firstIntroductions seen (timelineVisits P (forwardPaidCompilation P k (jobs.take i.val)))).length ∧
      L.resourceRank (L.bornEdge j false)=j.val+1 ∧
      L.pivot j∈(P.data (jobs.get i).caller).focus ∧
      focus i={L.bornEdge j false,L.bornEdge j true} ∧
      (P.data (root i)).parent=some (f i) ∧ faceVerts (f i)=L.birthVertices j := by
    by_cases hi : i∉old
    · have hEq := Option.some.inj ((hPos i hi).symm.trans he)
      exact hEq ▸ (hFresh i hi).choose_spec
    · unfold pos at he
      rw [dite_eq_right hi] at he
      cases he
  have hName : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact (((List.pairwise_iff_get.mp hTime) i j h).ne
        (hCommon _ (List.get_mem _ _) _ (List.get_mem _ _) _ he)).elim
    · exact h
    · exact (((List.pairwise_iff_get.mp hTime) j i h).ne
        (hCommon _ (List.get_mem _ _) _ (List.get_mem _ _) _ he.symm)).elim
  have hPosInj (i j : Fin jobs.length) (u : Fin ord.length)
      (hi : pos i=some u) (hj : pos j=some u) : i=j := by
    apply hName
    exact offer_eq_of_verts_eq ((hAt i u hi).2.2.2.2.2.2.trans
      (hAt j u hj).2.2.2.2.2.2.symm)
  have hFocusDis (i j : Fin jobs.length) (hi : i∉old) (hj : j∉old) (hne : i≠j) :
      Disjoint (focus i) (focus j) := by
    rw [(hFresh i hi).choose_spec.2.2.2.2.1,(hFresh j hj).choose_spec.2.2.2.2.1]
    exact L.distinct_birth_pairs_disjoint (fun he => hne
      (hPosInj i j _ (hPos i hi) ((hPos j hj).trans (congrArg some he.symm))))
  let S := (Finset.univ : Finset (Fin ord.length)).filter fun j => ∃ i,pos i=some j
  let base := forwardPositiveBase L S
  let marks := L.repairMarks offers
  let core := base∪L.asResourceForest.retain marks
  let src (i : Fin jobs.length) := edge ((visit P (jobs.get i).caller (jobs.get i).offer).pivot false)
    ((visit P (jobs.get i).caller (jobs.get i).offer).pivot true)
  have hSrc (i : Fin jobs.length) : src i∈(P.data (jobs.get i).caller).focus := by
    have hCat := forward_ready_catalogue P seen jobs hReady (jobs.get i) (List.get_mem _ i)
    have hh := (visit_spec P hCat).2
    have hO := hCanon _ (List.mem_toFinset.mpr (P.focusInHost _ _ hh))
    change (visit P (jobs.get i).caller (jobs.get i).offer).pivot false <
      (visit P (jobs.get i).caller (jobs.get i).offer).pivot true at hO
    unfold src
    rw [edge_of_le hO.le]
    exact hh
  have hBaseF := forward_actual_positive_base_gap L offers f src pos
    (fun i => hPast i _ (hSrc i))
    (fun i j h => by
      refine ⟨(hAt i j h).2.2.2.2.2.2,?_⟩
      have hh := (hAt i j h).1
      change _=edge ((ord.get j).pivot false) ((ord.get j).pivot true)
      rw [hh])
    (fun i h => by
      apply hOld
      by_contra hn
      rw [hPos _ hn] at h
      cases h)
  have hBorn (i : Fin jobs.length) (hi : i∉old) (b : Bool) :
      L.bornEdge (hFresh i hi).choose b∈base :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨((hFresh i hi).choose,b),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hPos i hi⟩,Finset.mem_univ _⟩,rfl⟩)
  let direct := (Finset.univ \ old).filter (fun i => ∃ e∈marks,e∈focus i)
  let entrance := (Finset.univ \ old).filter (fun i : Fin jobs.length =>
    ∃ e∈forwardRepairBoundary L.asResourceForest base marks,
      ∃ p∈focus i,L.resourceParent e=some p)
  let skip := old∪direct∪entrance
  have hDCard : direct.card≤marks.card := forward_root_contacts_card marks direct focus
    (fun i hi j hj h => hFocusDis i j (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).2 h)
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have hECard : entrance.card≤marks.card := forward_repair_tainted_root_count L.asResourceForest base marks
    hBaseF.2.2 entrance focus
    (fun i hi j hj h => hFocusDis i j (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).2 h)
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have hOCard : old.card≤2*L.extra.card := by
    rw [←H.extraSnapshot_eq P hHost hCanon hSeed]
    exact actual_forward_old_jobs_card P k jobs hHost hCanon seen seed hSeed hReady hEnabled
      hTime hCommon G raw mark ty hSame hActual
  have hBound : skip.card≤(4*a+26)*L.extra.card := by
    have hs1 := Finset.card_union_le (old∪direct) entrance
    have hs2 := Finset.card_union_le old direct
    have hm := L.repairMarks_card offers a hSparse
    change (old∪direct∪entrance).card≤_
    nlinarith only [hs1,hs2,hDCard,hECard,hOCard,hm]
  let kept := {i : Fin jobs.length // i∉skip}
  have hKeepOld (i : kept) : i.val∉old :=
    fun h => i.property (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  let selected (i : kept) := (hFresh i.val (hKeepOld i)).choose
  have hRec (i : kept) := (hFresh i.val (hKeepOld i)).choose_spec
  have hRootBase (i : kept) : focus i.val⊆base := by
    intro e he
    rw [(hRec i).2.2.2.2.1] at he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl
    · exact hBorn i.val (hKeepOld i) false
    · exact hBorn i.val (hKeepOld i) true
  have hReg (i : kept) : NativeFocus P L offers (root i.val) := by
    intro e he
    have hNoMark : e∉marks := fun h =>
      i.property (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hKeepOld i⟩,e,h,he⟩)))
    change e∈focus i.val at he
    rw [(hRec i).2.2.2.2.1] at he
    have hB (b : Bool) (hb : e=L.bornEdge (selected i) b) :
        e∈L.ordinary ∧ e∉marks ∧ (e∉L.seed → ∃ T,(P.data (root i.val)).parent=some T ∧ L.ownsType e T) :=
      ⟨hb.symm ▸ L.bornEdge_ordinary _ _,hNoMark,
        fun _ => ⟨f i.val,(hRec i).2.2.2.2.2.1,selected i,b,hb,(hRec i).2.2.2.2.2.2⟩⟩
    rcases (Finset.mem_insert.mp he) with h|h
    · exact hB false h
    · exact hB true (Finset.mem_singleton.mp h)
  have hNoSeed (i : kept) : ∀ e∈focus i.val,e∉L.seed := by
    intro e he
    rw [(hRec i).2.2.2.2.1] at he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl
    · exact L.bornEdge_not_seed _ false
    · exact L.bornEdge_not_seed _ true
  have hInFull (i : Fin jobs.length) : block i⊆full := fun x hx => List.mem_flatMap.mpr
    ⟨jobs.get i,List.get_mem _ _,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)⟩
  have hMark : marks⊆L.asResourceForest.retain marks :=
    BirthLog.marks_in_retained_core L offers
  have hData (i : kept) := forward_positive_native_certificate P L base marks offers hBaseF.1
    hBaseF.2.2 hMark (fun _ he => Finset.mem_union_left _ (Finset.mem_union_left _ he))
    (root i.val) (hRootBase i) (hReg i) (hNoSeed i)
    (timed_causal _ _ _ _ _ _ ({root i.val},∅) rfl)
    H (hInFull i.val) (H.birthLog_enrolled P hHost hCanon hSeed) hHost
    (fun T hT => List.mem_toFinset.mpr hT) hDisabled
    (by
      intro o ho j hJ hP b hIn
      rcases Finset.mem_union.mp hIn with h0|hB
      · rcases Finset.mem_union.mp h0 with hS|hE
        · exact L.bornEdge_not_seed j b hS
        · exact Finset.disjoint_left.mp L.asEnrollment.disjoint (L.bornEdge_ordinary j b) hE
      · have hj := (born_in_selected_core_iff L S j b).mp (Finset.mem_union_right _ hB)
        obtain ⟨l,hl⟩ := (Finset.mem_filter.mp hj).2
        have hL := hAt l j hl
        have he : P.kind o=f l := offer_eq_of_verts_eq (hJ.trans hL.2.2.2.2.2.2.symm)
        have hLT : (selected i).val < j.val := by
          have hh := L.asResourceForest.depth_strict _ (L.ordinaryWithin (L.bornEdge_ordinary j b)) _
            (L.resourceParent_birth j b)
          change L.resourceRank (edge (L.parent j false) (L.parent j true))<
            L.resourceRank (L.bornEdge j b) at hh
          have hri : L.rank (L.label (selected i))=(selected i).val+1 := by
            rw [←L.resourceRank_born (selected i) false]
            exact (hRec i).2.2.1
          have hrj : L.rank (L.label j)=j.val+1 := by
            rw [←L.resourceRank_born j false]
            exact hL.2.2.1
          rw [born_pair_rank_level P L (selected i) (hRec i).2.2.2.2.1 _ hP,
            L.resourceRank_born j b,hri,hrj] at hh
          exact Nat.lt_of_succ_lt_succ hh
        have hIL : i.val < l := by
          change i.val.val < l.val
          exact lt_of_not_ge (fun hn => by
            have hm := forward_prefix_birth_length_mono P k seen jobs hn
            rw [←hL.2.1,←(hRec i).2.1] at hm
            exact (not_lt_of_ge hm) hLT)
        have hW := timed_invocation_below_top (jobs.get i.val).get P.catalog P.next k
          (root i.val) ((jobs.get i.val).get (jobs.get i.val).offer) ho
        rw [hCommon _ (List.get_mem _ _) _ (List.get_mem _ _) o he] at hW
        exact lt_asymm ((List.pairwise_iff_get.mp hTime) i.val l hIL) hW)
    (by
      intro e he p hp hParent
      have hEn : i.val∈entrance := Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hKeepOld i⟩,e,he,p,hp,hParent⟩
      exact i.property (Finset.mem_union_right _ hEn))
  let family (i : kept) : ForkAssayEvidence P L offers core full := by
    have hQ := hData i
    have hCov : coversFocus L.enrolled (focus i.val) :=
      fun e he => (Finset.mem_filter.mp (L.ordinaryWithin ((hReg i e he).1))).2
    exact ForkAssayEvidence.of_forward P L offers core (hInFull i.val)
      (timed_safe _ _ _ _ _ _ hCov) (timed_causal _ _ _ _ _ _ ({root i.val},∅) rfl)
      (fun e he => Finset.mem_union_left _ (hRootBase i he)) (hReg i)
      (hMark.trans Finset.subset_union_right) (fun c o ho => (hQ.2.1 c o ho).2.1)
      hQ.1 (fun c o ho => (hQ.2.1 c o ho).1) hQ.2.2 _
      (born_pair_rank_level P L (selected i) (hRec i).2.2.2.2.1) hSlot
  have hOwn := fork_assays_eager_type_unique_from_enabled_reads P L offers core H
    (H.birthLog_enrolled P hHost hCanon hSeed) hHost
    (fun T hT => List.mem_toFinset.mpr hT) hSlot family
    (fun i c o ho => ((hData i).2.1 c o ho).2.2)
    (fun i j h => by
      change Disjoint (focus i.val) (focus j.val)
      exact hFocusDis i.val j.val (hKeepOld i) (hKeepOld j) (fun he => h (Subtype.ext he)))
  refine ⟨skip,?_,?_,?_,?_⟩
  · rw [H.extraSnapshot_eq P hHost hCanon hSeed]
    exact hBound
  · intro i hi c o ho
    exact ((hData ⟨i,hi⟩).2.1 c o ho).2.2
  · intro i hi l c o ho he
    obtain ⟨j,hJ,_,hf,hOut⟩ := (hData ⟨i,hi⟩).2.2 c o ho
    cases hp : pos l with
    | none =>
      have hl : l∈old := by
        by_cases hN : l∈old
        · exact hN
        · rw [hPos l hN] at hp
          cases hp
      have hBirth : L.asEnrollment.birthFace (f l) := by
        have hF : faceVerts (f l)=L.birthVertices j :=
          (congrArg faceVerts he).symm.trans hJ
        refine ⟨L.label j,by rw [hF]; exact Finset.mem_insert_self _ _,L.freshRank j,?_⟩
        rw [hF]
        change _=insert _ (L.backSlots (L.label j))
        rw [L.backSlots_at_birth]
        rfl
      exact (hOld l hl).2.2 hBirth
    | some u =>
      have hu := hAt l u hp
      have hJ' : j=u := L.birthVertices_injective (hJ.symm.trans
        ((congrArg faceVerts he).trans hu.2.2.2.2.2.2))
      subst u
      have hS : j∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,hp⟩
      have hK : L.bornEdge j false∈core := Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j,false),
          Finset.mem_product.mpr ⟨hS,Finset.mem_univ _⟩,rfl⟩))
      exact (hOut _ (hf.symm ▸ Finset.mem_insert_self _ _)).2 hK
  · intro i hi j hj c o d p ho hp he
    obtain ⟨heq,hO⟩ := hOwn ⟨i,hi⟩ ⟨j,hj⟩ c o d p ho hp he
    exact ⟨congrArg Subtype.val heq,hO⟩

end
end JSP960.TrueFourCycle
