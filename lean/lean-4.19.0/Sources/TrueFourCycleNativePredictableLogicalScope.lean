module

public import TrueFourCycleNativeScopedReplayClock
@[expose] public section

/-! A clock's private origin is a predictable function of the
literal call address, rather than a choice made after inspecting a
completed history. The earliest ordinary ancestor face carries
exactly one planted resource; with no ancestor use the read face. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m : ℕ}

def earliestLogicalFace (ban : Finset Offer) (o : Address Root g os B) : Offer :=
  match (ordinaryPrivateTail ban o.1.history.back).getLast? with
  | none => o.2.val
  | some T => T.val

noncomputable def logicalSeedPort (seed : Finset Edge) (ban : Finset Offer) (o : Address Root g os B) :
    Option (HostEdge g) := by
  classical
  exact if h : ∃ a : HostEdge g,a.val∈seed ∧ a.val∈faceEdges (earliestLogicalFace ban o)
    then some h.choose else none

def predictableScopedReplayClock {Rep : Type*}
    (seed : Finset Edge) (ban : Finset Offer) (o : Address Root g os B) (rep : Rep) :
    ScopedReplayClock g os B ban Rep := by
  classical
  exact (if h : o.2.val∈ban then .inl o.2 else
    match logicalSeedPort seed ban o with
    | none => .inl o.2
    | some e => .inr (e,logicalPrivateAddress ban e o h),rep)

theorem RegisteredPortWord.nil_starts_in_seed
    {L : BirthLog m} {ban : Finset Offer} {e : Edge}
    (h : RegisteredPortWord (os:=os) L ban e []) : e∈L.seed := by
  cases h with | root h => exact h

theorem RegisteredPortWord.first_face_contains_nearest_seed
    {L : BirthLog m} {ban : Finset Offer} {offers : Finset Offer}
    {e : Edge} {xs : List (OfferType (trimOffers os ban))}
    (h : RegisteredPortWord L ban e xs)
    (hCore : (birthLogBoundaryForest L (L.repairMarks offers)).core=L.seed) :
    let F := birthLogBoundaryForest L (L.repairMarks offers)
    (F.nearestCore e∈L.seed) ∧
      ∀ z, xs.getLast?=some z → F.nearestCore e∈faceEdges z.val := by
  intro F
  induction h with
  | @root e he =>
    have hC : e∈F.core := hCore.symm ▸ he
    rw [F.nearestCore_identity hC]
    exact ⟨he,by simp⟩
  | @born i b u w hShape hW ih =>
    have hN : L.bornEdge i b∈F.nodes := L.ordinaryWithin (L.bornEdge_ordinary i b)
    have hNot : L.bornEdge i b∉F.core := fun h=>L.bornEdge_not_seed i b (hCore ▸ h)
    have hParent := L.resourceParent_birth i b
    have hEq := F.nearestCore_parent hN hNot hParent
    rw [hEq]
    refine ⟨ih.1,?_⟩
    intro z hz
    cases w with
    | nil =>
      have hSame : z=u := (Option.some.inj hz).symm
      subst z
      have hs := hW.nil_starts_in_seed
      have hs' : edge (L.parent i false) (L.parent i true)∈F.core := hCore.symm ▸ hs
      rw [F.nearestCore_identity hs',L.birthFace_edges i hShape]
      simp
    | cons v vs =>
      exact ih.2 z (by simpa only [List.getLast?_cons_cons] using hz)

theorem earliestLogicalFace_offcore
    (ban : Finset Offer) (o : Address Root g os B) (ho : o.2.val∉ban) :
    earliestLogicalFace ban o∈os ∧ earliestLogicalFace ban o∉ban := by
  unfold earliestLogicalFace
  split
  · exact ⟨List.mem_toFinset.mp o.2.property,ho⟩
  · rename_i T _
    exact (mem_trim_iff os ban _).mp (List.mem_toFinset.mp T.property)

theorem logicalSeedPort_unique_when_present
    {seed : Finset Edge} {seen : Finset ℕ} (hAll : within seen g.toFinset=seed)
    (ban : Finset Offer) (o : Address Root g os B)
    (hH : faceEdges (earliestLogicalFace ban o)⊆g.toFinset)
    (hN : ¬faceEdges (earliestLogicalFace ban o)⊆seed)
    (e : HostEdge g) (he : e.val∈seed) (heF : e.val∈faceEdges (earliestLogicalFace ban o)) :
    logicalSeedPort seed ban o=some e := by
  classical
  have h : ∃ a : HostEdge g,a.val∈seed ∧ a.val∈faceEdges (earliestLogicalFace ban o) := ⟨e,he,heF⟩
  unfold logicalSeedPort
  rw [dite_eq_left h]
  exact congrArg some (Subtype.ext (outside_face_has_unique_planted_resource hAll hH hN
    h.choose_spec.1 he h.choose_spec.2 heF))

set_option maxHeartbeats 3300000 in
theorem actual_old_offcore_clock_has_predictable_origin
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
    (r : Call Root g os B) (hr : (physicalCall r).focus⊆seed)
    (hRword : r.history.back=[] ∧ r.parent=none)
    (hLocal : Causal nextCall ({r},∅) ys)
    (hB : 0<B) (hDepth : ∀ c o,Action.invoke c o∈ys → c.history.back.length<B)
    {c : Call Root g os B} {o : Address Root g os B}
    (ho : Action.read c o∈ys) (hO : o.2.val∉ban) :
    ∃ e : HostEdge g,logicalSeedPort seed ban o=some e ∧
      oldTouchedConePort (actualPresentation Root g os B hinit) seed {r} ys e.val ∧
      InLogicalPort ban e (logicalPrivateReroot ban e o.1) ∧
      logicalPrivateAddress ban e o hO∈catalog (logicalPrivateReroot ban e o.1) := by
  classical
  let P := actualPresentation Root g os B hinit
  have hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
    fun e he=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
  have hs : seed⊆within seen g.toFinset := hAll ▸ Finset.Subset.rfl
  let L := h.birthLog P hHost hCanon hs
  let F := birthLogBoundaryForest L (L.repairMarks os.toFinset)
  have hEx : L.extra=∅ := (h.extraSnapshot_eq P hHost hCanon hs).symm.trans hClean
  have hF : F.core=seed := birthLogBoundaryForest_of_empty_extra_core L os.toFinset hEx
  obtain ⟨e,hTouch,hReach,hCat,hOwn⟩ :=
    actual_clean_offcore_read_has_canonical_deep_logical_port hinit h hc hSub hCanon hAll hRoots
      ban hBan hClean r hr hRword hLocal hB hDepth c o ho hO
  obtain ⟨f,hf,hFT⟩ := (P.sound c o (h.read_focus_known_at_end P (hSub ho)).1).2.2
  have hEq : F.nearestCore f=e.val := hOwn f hf (mem_faceEdges.mpr hFT)
  have hC : o.1=c := (catalog_mem.mp (h.read_focus_known_at_end P (hSub ho)).1).1
  obtain ⟨hw,_⟩ := actual_clean_caller_has_canonical_word hinit h hc hSub hCanon hAll hRoots
    ban hBan hClean r hr hRword.1 hLocal hDepth c o ho
  have hWord : RegisteredPortWord L ban f (ordinaryPrivateTail ban o.1.history.back) := hC.symm ▸ hw f hf
  obtain ⟨heS,heQ⟩ := hWord.first_face_contains_nearest_seed (offers:=os.toFinset) hF
  have heSeed := hEq ▸ heS
  have hRootF : e.val∈faceEdges (earliestLogicalFace ban o) := by
    unfold earliestLogicalFace
    split
    · rename_i heP
      have hN : ordinaryPrivateTail ban o.1.history.back=[] := List.getLast?_eq_none_iff.mp heP
      rw [hN] at hWord
      have hfSeed : f∈seed := hWord.nil_starts_in_seed
      have hfCore : f∈F.core := hF.symm ▸ hfSeed
      have heF : f=e.val := (F.nearestCore_identity hfCore).symm.trans hEq
      exact heF ▸ mem_faceEdges.mpr hFT
    · rename_i proto hp
      exact hEq ▸ heQ proto hp
  have hO' := earliestLogicalFace_offcore ban o hO
  refine ⟨e,logicalSeedPort_unique_when_present hAll ban o (hHost _ hO'.1)
    (fun h=>hO'.2 ((hBan _ hO'.1).mpr h)) e heSeed hRootF,hTouch,hReach,hCat⟩

end
end JSP960.TrueFourCycle

