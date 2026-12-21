module

public import TrueFourCycleNativeLateOldDisjointStems
public import TrueFourCycleNativeLateDecodedRosterDensity
public import TrueFourCycleNativeLateOldIntrinsicTags
@[expose] public section

/-! Literal extraction of the actual old paying roster. The one
phase per marked endpoint word suffices for *all* assigned gates;
we never choose a new phase at every ancestral step. Paying foci
are disjoint after removing the bounded fork gates. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
local instance (ban : Finset Offer) : DecidableEq (OfferType (trimOffers os ban)) := Classical.decEq _

theorem static_interior_owner_exists
    (M : Finset Edge) (w : Edge→List (OfferType (trimOffers os ban))) (tag : M→HostEdge g)
    (T : ↑(retainedInteriorRoster M w tag)) :
    ∃ q : M,∃ i : ℕ, i + 1 < (w q.val).reverse.length ∧ 0 < i ∧ (w q.val).reverse[i]?=some T.val := by
  classical
  have h := (Finset.mem_sdiff.mp T.property).1
  obtain ⟨q,hq,hT⟩ := Finset.mem_biUnion.mp h
  obtain ⟨i,hi,hPos,hEq⟩ := mem_interiorWordTypes_has_paid_position _ _ hT
  exact ⟨⟨q,hq⟩,i,hi,hPos,hEq⟩

def staticInteriorOwner
    (M : Finset Edge) (w : Edge→List (OfferType (trimOffers os ban))) (tag : M→HostEdge g)
    (T : ↑(retainedInteriorRoster M w tag)) : M :=
  Classical.choose (static_interior_owner_exists M w tag T)

def staticInteriorPosition
    (M : Finset Edge) (w : Edge→List (OfferType (trimOffers os ban))) (tag : M→HostEdge g)
    (T : ↑(retainedInteriorRoster M w tag)) : ℕ :=
  Classical.choose (Classical.choose_spec (static_interior_owner_exists M w tag T))

theorem static_interior_owner_position
    (M : Finset Edge) (w : Edge→List (OfferType (trimOffers os ban))) (tag : M→HostEdge g)
    (T : ↑(retainedInteriorRoster M w tag)) :
    let q := staticInteriorOwner M w tag T
    let i := staticInteriorPosition M w tag T
    i + 1 < (w q.val).reverse.length ∧ 0 < i ∧ (w q.val).reverse[i]?=some T.val :=
  Classical.choose_spec (Classical.choose_spec (static_interior_owner_exists M w tag T))

set_option maxHeartbeats 8500000 in
theorem actual_old_gates_in_static_word_owner_roster
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (D : ℕ) (hD : D≤B)
    (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (j₀ : Fin Js.length)
    (hSeen : ∀ J∈Js,coversFocus seen (physicalCall J.root).focus)
    (hRoots : ∀ J∈Js,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[])
    (hRaw : ∀ j : Fin Js.length,¬RawReach Js[j.val].get catalog nextCall D
        Js[j.val].root Js[j.val].cutoff)
    (old : CatalogTape Root g os B)
    (hOld : old<+:mixedTrace (actualPresentation Root g os B hinit) D Js)
    (hCh : Chronology (actualPresentation Root g os B hinit) seen old)
    (hClean : extraSnapshot (actualPresentation Root g os B hinit) seed seen old=∅)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (M : Finset Edge) (w : Edge→List (OfferType (trimOffers os ban))) (tag : M→HostEdge g)
    (hReadWord : ∀ q : M,(w q.val).reverse≠[]→OldPrivateReadWord seed ban (tag q) old (w q.val).reverse) :
    let P := actualPresentation Root g os B hinit
    let hs : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
    let hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
      fun e he=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
    let L := hCh.birthLog P hHost hCanon hs
    let S := retainedInteriorRoster M w tag
    (∀ q∈M,RegisteredPortWord L ban q (w q)) →
    let chooseWord := staticInteriorOwner M w tag
    let choosePos := staticInteriorPosition M w tag
    ∃ (choosePhase : M→Fin Js.length)
      (caller : S→Call Root g os B) (gate : S→Address Root g os B),
      (L.retainedBirths M).card≤S.card+2*M.card+M.card^2 ∧
      (∀ T U : S,T≠U → Disjoint (physicalCall (caller T)).focus (physicalCall (caller U)).focus) ∧
      (∀ T : S,(gate T).2.val=T.val.val ∧ (gate T).1=caller T) ∧
      (∀ T : S,
        let word := (w (chooseWord T).val).reverse
        choosePos T + 1 < word.length ∧ 0 < choosePos T ∧ word[choosePos T]?=some T.val ∧
          logicalSeedPort seed ban (gate T)=some (tag (chooseWord T)) ∧
          privateCallWord ban (gate T).1=word.take (choosePos T)) ∧
      (∀ T : S,
        let j := choosePhase (chooseWord T)
        let job := Js[j.val]
        let part := cutMixedJobBlocks P D Js old.length j
        Action.invoke (caller T) (gate T)∈part ∧
          (timed job.get catalog nextCall D (caller T) (job.get (gate T))).1⊆part ∧
          (timed job.get catalog nextCall D (caller T) (job.get (gate T))).2=true) := by
  classical
  intro P hs hHost L S hW chooseWord choosePos
  let W := fun q : M=>(tag q,(w q.val).reverse)
  obtain ⟨hBudget,_,hSep⟩ := retained_interiors_union_has_bounded_root_tip_and_branch_loss L M w tag hW
  have hPhase (q : M) : ∃ j : Fin Js.length,
      ∀ i : ℕ,i + 1 < (W q).2.length→∃ (c : Call Root g os B) (o : Address Root g os B),
        let job := Js[j.val]
        let part := cutMixedJobBlocks P D Js old.length j
        Action.invoke c o∈part ∧ ∃ ho : o.2.val∉ban,
        logicalSeedPort seed ban o=some (W q).1 ∧
        addressGateWord (logicalPrivateAddress ban (W q).1 o ho)=(W q).2.take (i+1) ∧
        privateCallWord ban o.1=(W q).2.take i ∧
        (timed job.get catalog nextCall D c (job.get o)).1⊆part ∧
        (timed job.get catalog nextCall D c (job.get o)).2=true := by
    by_cases hn : (W q).2=[]
    · exact ⟨j₀,fun i hi=>(by simp [hn] at hi)⟩
    · obtain ⟨j,d,last,hl,hlast,ht,hw,hW⟩ :=
        retained_read_word_has_all_interior_positive_assays_in_one_actual_phase hinit seed seen ban
          (W q).1 D hD Js hSeen hRoots hRaw old hOld (W q).2 hn (hReadWord q hn)
      exact ⟨j,hW⟩
  choose phase hSelect using hPhase
  let own : S→M := chooseWord
  let pos : S→ℕ := choosePos
  have hi (T : S) : pos T + 1 < (W (own T)).2.length ∧
      0 < pos T ∧ (W (own T)).2[pos T]?=some T.val := static_interior_owner_position M w tag T
  let part (j : Fin Js.length) := cutMixedJobBlocks P D Js old.length j
  have hEachPaid (T : S) : ∃ (c : Call Root g os B) (o : Address Root g os B),
      let j := phase (own T)
      let job := Js[j.val]
      Action.invoke c o∈part j ∧ ∃ ho : o.2.val∉ban,
      logicalSeedPort seed ban o=some (W (own T)).1 ∧
      addressGateWord (logicalPrivateAddress ban (W (own T)).1 o ho)=(W (own T)).2.take (pos T+1) ∧
      privateCallWord ban o.1=(W (own T)).2.take (pos T) ∧
      (timed job.get catalog nextCall D c (job.get o)).1⊆part j ∧
      (timed job.get catalog nextCall D c (job.get o)).2=true :=
    hSelect (own T) (pos T) (hi T).1
  choose caller gate hPaid using hEachPaid
  let slot (T : S) := phase (own T)
  let roots := range (fun j : Fin Js.length=>Js[j.val].root)
  have hR (r : Call Root g os B) (hr : r∈roots) : (physicalCall r).focus⊆seed := by
    obtain ⟨j,rfl⟩ := hr
    exact (hRoots _ (List.getElem_mem j.isLt)).1
  have hCa : Causal nextCall (roots,∅) old := by
    obtain ⟨tail,hTail⟩ := hOld
    apply (hTail.symm ▸ mixedTrace_causal P D Js (roots,∅) ?_).prefix
    intro J hJ
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hJ
    exact ⟨⟨i,hi⟩,congrArg MixedJob.root he⟩
  obtain ⟨hMem,_,hLocalCh,hLocalCa⟩ := actual_mixed_prefix_cut_blocks P D Js hOld seen
    (fun j=>hSeen _ (List.getElem_mem j.isLt))
  have hSub (j : Fin Js.length) : part j⊆old := fun a ha=>(hMem a).mpr ⟨j,ha⟩
  have hBlocks := actual_old_prefix_and_declared_markers_have_local_bounds hinit seed seen D Js
    hSeen hRoots old hOld []
  have hOldCap : ∀ c o,Action.invoke c o∈old → c.history.back.length<B := by
    intro c o h
    exact ((hBlocks old ⟨[],by simp⟩ c o h).2).trans_le hD
  have hIncoming (T : S) : Action.read (caller T) (gate T)∈part (slot T) :=
    invoke_member_keeps_caller_read (hLocalCa (slot T)) (hPaid T).1
  have hCaller (T : S) : (gate T).1=caller T :=
    (catalog_mem.mp ((hLocalCh (slot T)).read_focus_known_at_end P (hIncoming T)).1).1
  have hAddr (T : S) : (gate T).2.val=T.val.val := by
    obtain ⟨hn,hTag,hAddr,hStem,_⟩ := (hPaid T).2
    have hLast := congrArg List.getLast? hAddr
    rw [private_read_word_eq,List.getLast?_append,List.getLast?_singleton,Option.some_or,
      last_of_exact_prefix _ _ (by have hL := (hi T).1; omega),(hi T).2.2] at hLast
    exact congrArg (fun a : OfferType (trimOffers os ban)=>a.val) (Option.some.inj hLast)
  refine ⟨phase,caller,gate,hBudget,?_,fun T=>⟨hAddr T,hCaller T⟩,?_,?_⟩
  · intro T U hTU
    have hNe : T.val≠U.val := fun he=>hTU (Subtype.ext he)
    have hDiff := hSep T.val U.val T.property U.property hNe (own T) (own U) (pos T) (pos U)
      ((Nat.lt_succ_self _).trans (hi T).1) ((Nat.lt_succ_self _).trans (hi U).1) (hi T).2.2 (hi U).2.2
    classical
    let sel : Bool→S := fun b=>if b then U else T
    let j : Bool→Fin Js.length := slot∘sel
    let t : Bool→HostEdge g := fun b=>(W (own (sel b))).1
    have hRawDis := actual_old_rows_with_distinct_nonempty_tagged_stems_disjoint hinit hCh hCa hCanon hAll hR ban
      hBan hClean (fun b=>Js[(j b).val].root) (part∘j)
      (fun b=>(hRoots _ (List.getElem_mem (j b).isLt)).1)
      (fun b=>(hRoots _ (List.getElem_mem (j b).isLt)).2)
      (fun b=>hLocalCa (j b)) (fun b=>hSub (j b))
      (fun b c o ho=>hOldCap c o (hSub (j b) ho))
      (gate∘sel) (fun b=>by
        change Action.read (gate (sel b)).1 (gate (sel b))∈part (slot (sel b))
        rw [hCaller]
        exact hIncoming (sel b))
      t (fun b=>by
        obtain ⟨_,hB,_,_,_⟩ := (hPaid (sel b)).2
        exact hB)
      (by
        change ordinaryPrivateTail ban (gate U).1.history.back≠[]
        obtain ⟨_,_,_,hSt,_⟩ := (hPaid U).2
        intro hn
        have hL := congrArg List.length hSt
        have hM := (hi U).1
        have hP := (hi U).2.1
        simp only [privateCallWord,hn,List.reverse_nil,List.length_nil,List.length_take,
          min_eq_left (by omega : pos U≤(W (own U)).2.length)] at hL
        omega)
      (by
        change ((W (own T)).1,privateCallWord ban (gate T).1)≠
          ((W (own U)).1,privateCallWord ban (gate U).1)
        obtain ⟨_,_,_,hST,_⟩ := (hPaid T).2
        obtain ⟨_,_,_,hSU,_⟩ := (hPaid U).2
        rw [hST,hSU]
        exact hDiff)
    change Disjoint (physicalCall (gate T).1).focus (physicalCall (gate U).1).focus at hRawDis
    simpa only [hCaller] using hRawDis
  · intro T
    obtain ⟨_,hTag,_,hSt,_⟩ := (hPaid T).2
    exact ⟨(hi T).1,(hi T).2.1,(hi T).2.2,hTag,hSt⟩
  · intro T
    obtain ⟨hI,_,_,_,_,hPay⟩ := hPaid T
    exact ⟨hI,hPay⟩

end
end JSP960.TrueFourCycle
