module

public import TrueFourCycleNativePrivateDeepPort
public import TrueFourCycleNativeCleanBirthVisit
@[expose] public section

/-! The logical suffix of a real caller is not a new encoding
choice. Before an additional extra it is the unique birth word
of either resource at that caller, even across priority replicas. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O C Root : Type*} {g : Graph} {os : List Offer} {B m : ℕ}

set_option maxHeartbeats 1800000 in
theorem clean_noncore_invocation_has_birth_step
    (P : Presentation O C g os)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)} {roots : Set C}
    (h : Chronology P seen xs) (hc : Causal P.next (roots,∅) xs)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(P.data c).focus⊆seed)
    (offers : Finset Offer) (hOffer : ∀ T∈os,T∈offers)
    (hClean : extraSnapshot P seed seen xs=∅)
    (c : C) (o : O) (ho : Action.invoke c o∈xs) (hOff : ¬faceEdges (P.kind o)⊆seed) :
    let hSeed : seed⊆within seen g.toFinset := hAll ▸ Finset.Subset.refl _
    let L := h.birthLog P hHost hCanon hSeed
    ∃ i,faceVerts (P.kind o)=L.birthVertices i ∧
      edge (L.parent i false) (L.parent i true)∈(P.data c).focus ∧
      (P.data (P.next o)).focus={L.bornEdge i false,L.bornEdge i true} := by
  classical
  intro hSeed L
  have hEx : L.extra=∅ := (h.extraSnapshot_eq P hHost hCanon hSeed).symm.trans hClean
  have hMark : L.repairMarks offers=∅ := by
    apply Finset.card_eq_zero.mp
    have hS (U : Finset ℕ) : (within U L.seed).card≤L.seed.card*U.card := by
      by_cases he : U=∅
      · simp [he,within]
      · exact (Finset.card_filter_le _ _).trans
          (Nat.le_mul_of_pos_right _ (Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp he)))
    have hBound := L.repairMarks_card offers L.seed.card hS
    rwa [hEx,Finset.card_empty,mul_zero,Nat.le_zero] at hBound
  have hK : L.asResourceForest.retain (L.repairMarks offers)=∅ := by simp [ResourceForest.retain,hMark]
  have hKinds := preplanted_enabled_or_inside P seed seen hHost hAll
  have hOri := preplanted_outside_orientation P hHost h hc hCanon hSeed hKinds hRoots offers hOffer
  have hEn := h.birthLog_enrolled P hHost hCanon hSeed
  obtain ⟨hCat,hVerts⟩ := h.invoked_face_known P ho
  have hTy := (P.sound c o hCat).1
  have hAd : L.asEnrollment.admitted (P.kind o) :=
    ⟨L.known_face_registered _ (hHost _ hTy) (hEn.symm ▸ hVerts),(hKinds _ hTy).resolve_right hOff⟩
  have hRead : Action.read c o∈xs := by
    obtain ⟨pre,post,he⟩ := List.append_of_mem ho
    exact he.symm ▸ List.mem_append_left _ ((he ▸ hc).invoke_has_read)
  have hNat : NativeFocus P L offers c := by
    intro e he
    have hOrd : e∈L.ordinary := by
      have hu := actual_registered_focus_at_read P h hHost hCanon seed hSeed hRead he
      change e∈L.ordinary∪L.extra at hu
      simpa only [hEx,Finset.union_empty] using hu
    refine ⟨hOrd,by rw [hMark]; simp,fun hn=>?_⟩
    exact hOri.2 c o ho e he hOrd hn (by change e∉L.asResourceForest.retain (L.repairMarks offers); rw [hK]; simp)
  exact native_unmarked_children P L offers hCat (hOffer _ hTy) hAd hNat

inductive RegisteredPortWord (L : BirthLog m) (ban : Finset Offer) :
    Edge→List (OfferType (trimOffers os ban))→Prop
  | root {a : Edge} : a∈L.seed → RegisteredPortWord L ban a []
  | born (i : Fin m) (b : Bool) (u : OfferType (trimOffers os ban)) {w} :
      faceVerts u.val=L.birthVertices i →
      RegisteredPortWord L ban (edge (L.parent i false) (L.parent i true)) w →
      RegisteredPortWord L ban (L.bornEdge i b) (u::w)

theorem RegisteredPortWord.unique
    {L : BirthLog m} {ban : Finset Offer} {e f : Edge}
    {x y : List (OfferType (trimOffers os ban))}
    (hx : RegisteredPortWord L ban e x) (hy : RegisteredPortWord L ban f y) (hEF : e=f) :
    x=y := by
  induction hx generalizing f y with
  | @root a ha =>
    cases hy with
    | root => rfl
    | born i b u hW hRec =>
      exact (L.bornEdge_not_seed i b (hEF ▸ ha)).elim
  | @born i b u w hShape hRec ih =>
    cases hy with
    | root h =>
      exact (L.bornEdge_not_seed i b (hEF.symm ▸ h)).elim
    | @born j b' v z hSh hR =>
      have hCode : (i,b)=(j,b') := L.birth_code_injective hEF
      have hi : i=j := congrArg Prod.fst hCode
      subst j
      have hUV : u=v := Subtype.ext (offer_eq_of_verts_eq (hShape.trans hSh.symm))
      exact congrArg₂ List.cons hUV (ih hR rfl)

set_option maxHeartbeats 2900000 in
theorem actual_clean_caller_has_canonical_word
    (hinit : ∀ T∈os,Eligible g T)
    {seed : Finset Edge} {seen : Finset ℕ}
    {xs ys : List (Action (Call Root g os B) (Address Root g os B))}
    {roots : Set (Call Root g os B)}
    (h : Chronology (actualPresentation Root g os B hinit) seen xs)
    (hc : Causal nextCall (roots,∅) xs) (hSub : ys⊆xs)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (ban : Finset Offer) (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hClean : extraSnapshot (actualPresentation Root g os B hinit) seed seen xs=∅)
    (r : Call Root g os B) (hr : (physicalCall r).focus⊆seed) (hRword : r.history.back=[])
    (hLocal : Causal nextCall ({r},∅) ys)
    (hDepth : ∀ c o,Action.invoke c o∈ys → c.history.back.length<B) :
    let P := actualPresentation Root g os B hinit
    let hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
      fun e he=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
    let hs : seed⊆within seen g.toFinset := hAll ▸ Finset.Subset.rfl
    let L := h.birthLog P hHost hCanon hs
    ∀ c o,Action.read c o∈ys →
      (∀ e∈(physicalCall c).focus,RegisteredPortWord L ban e (ordinaryPrivateTail ban c.history.back)) ∧
      (ordinaryPrivateTail ban c.history.back≠[] →
        ∃ i,(physicalCall c).focus={L.bornEdge i false,L.bornEdge i true}) := by
  classical
  intro P hHost hs L
  let Good (c : Call Root g os B) :=
    (∀ e∈(physicalCall c).focus,RegisteredPortWord L ban e (ordinaryPrivateTail ban c.history.back)) ∧
    (ordinaryPrivateTail ban c.history.back≠[] →
      ∃ i,(physicalCall c).focus={L.bornEdge i false,L.bornEdge i true})
  have hBase : ReadyGood Good (({r} : Set (Call Root g os B)),(∅ : Set (Call Root g os B×Address Root g os B))) := by
    refine ⟨?_,by simp⟩
    intro c he
    have hE : c=r := he
    subst c
    refine ⟨?_,?_⟩
    · intro e he
      rw [hRword,ordinaryPrivateTail]
      exact .root (hr he)
    · rw [hRword,ordinaryPrivateTail]
      simp
  refine (hLocal.good_callers (G:=Good) hBase ?_).1
  intro c o hi hg
  have hi0 := hSub hi
  have hCat := (h.invoked_face_known P hi0).1
  have hTab := hBan _ (List.mem_toFinset.mp o.2.property)
  have hOld : (nextCall o).history.back=o.2::o.1.history.back :=
    History.push_back_of_lt _ _ ((catalog_mem.mp hCat).1.symm ▸ hDepth c o hi)
  have hEq := (catalog_mem.mp hCat).1
  rcases o with ⟨d,u⟩
  change d=c at hEq
  subst d
  by_cases hn : u.val∈ban
  · have hTail := ordinaryPrivateTail_named_next_empty ban (c,u) hn
    refine ⟨?_,fun hNo=>False.elim (hNo hTail)⟩
    intro e he
    rw [hTail]
    exact .root (hTab.mp hn ((Finset.mem_sdiff.mp ((P.childFocus _ _ hCat) ▸ he)).1))
  · obtain ⟨i,hShape,hPivot,hFocus⟩ := clean_noncore_invocation_has_birth_step P hHost h hc
      hCanon hAll hRoots os.toFinset (fun T=>List.mem_toFinset.mpr) hClean c (c,u) hi0 (fun h=>hn (hTab.mpr h))
    have hTail : ordinaryPrivateTail ban (nextCall (c,u)).history.back =
        trimmedPresentType ban u hn :: ordinaryPrivateTail ban c.history.back := by
      rw [hOld,ordinaryPrivateTail,dite_eq_right hn]
    refine ⟨?_,fun _=>⟨i,hFocus⟩⟩
    intro e he
    change e∈(P.data (P.next (c,u))).focus at he
    rw [hFocus] at he
    have hw := hg.1 _ hPivot
    rw [hTail]
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl
    · exact .born i false _ hShape hw
    · exact .born i true _ hShape hw

end
end JSP960.TrueFourCycle

