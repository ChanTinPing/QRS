module

public import TrueFourCycleNativePrivateLogicalCatalog
@[expose] public section

/-! Every deep read of an old physical branch has a genuine
origin-tagged private address. The logical word follows actual
invocations only. Eager reads may locate a child candidate but
do not append a word or choose an outside attachment. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

inductive InLogicalPort (ban : Finset Offer) (e : HostEdge g) :
    Call Unit g (trimOffers os ban) B→Prop
  | root : InLogicalPort ban e (rootCall () {e})
  | child {c} {o : Address Unit g (trimOffers os ban) B} :
      InLogicalPort ban e c → o∈catalog c → InLogicalPort ban e (nextCall o)

theorem ordinaryPrivateTail_named_next_empty
    (ban : Finset Offer) (o : Address Root g os B) (ho : o.2.val∈ban) :
    ordinaryPrivateTail ban (nextCall o).history.back=[] := by
  cases B with
  | zero => simp [nextCall,History.push,ordinaryPrivateTail]
  | succ B => simp [nextCall,History.push,ordinaryPrivateTail,ho,List.take_succ_cons]

theorem ordinaryPrivateTail_offcore_next_nonempty
    (ban : Finset Offer) (o : Address Root g os B) (ho : o.2.val∉ban) (hB : 0<B) :
    ordinaryPrivateTail ban (nextCall o).history.back≠[] := by
  cases B with
  | zero => omega
  | succ B => simp [nextCall,History.push,ordinaryPrivateTail,ho,List.take_succ_cons]

set_option maxHeartbeats 3900000 in
theorem actual_clean_offcore_read_has_deep_logical_port
    (hinit : ∀ T∈os,Eligible g T)
    {seed : Finset Edge} {seen : Finset ℕ} {full ys : List (Action (Call Root g os B) (Address Root g os B))}
    {roots : Set (Call Root g os B)}
    (h : Chronology (actualPresentation Root g os B hinit) seen full)
    (hc : Causal nextCall (roots,∅) full) (hSub : ys⊆full)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (ban : Finset Offer) (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hClean : extraSnapshot (actualPresentation Root g os B hinit) seed seen full=∅)
    (r : Call Root g os B) (hr : (physicalCall r).focus⊆seed)
    (hRootWord : r.history.back=[] ∧ r.parent=none)
    (hLocal : Causal nextCall ({r},∅) ys)
    (hB : 0<B)
    (hDepth : ∀ c o,Action.invoke c o∈ys → c.history.back.length<B) :
    ∀ c o,Action.read c o∈ys → ∀ ho : o.2.val∉ban,
      ∃ e : HostEdge g,oldTouchedConePort (actualPresentation Root g os B hinit) seed {r} ys e.val ∧
        InLogicalPort ban e (logicalPrivateReroot ban e o.1) ∧
        logicalPrivateAddress ban e o ho∈catalog (logicalPrivateReroot ban e o.1) := by
  classical
  let P := actualPresentation Root g os B hinit
  have hs : seed⊆within seen g.toFinset := hAll ▸ Finset.Subset.rfl
  have hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
    fun e he=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
  let L := h.birthLog P hHost hCanon hs
  let F := birthLogBoundaryForest L (L.repairMarks os.toFinset)
  have hA := clean_preplanted_entered_branches_have_one_actual_attachment
    P hHost h hc hCanon hAll hRoots os.toFinset (fun _=>List.mem_toFinset.mpr) hClean
  have hF : F.core=seed := hA.1
  have hHead := actual_catalog_caller_history_head hinit hLocal hB (by
    intro c he
    have hE : c=r := he
    subst c
    rw [hRootWord.1,hRootWord.2,List.head?_nil])
  let Inside (c : Call Root g os B) := NamedPrefixReach P seed ({r} : Set (Call Root g os B)) ys c ∧
    (physicalCall c).focus⊆seed ∧ ordinaryPrivateTail ban c.history.back=[]
  let Outside (c : Call Root g os B) := ∃ e : HostEdge g,
    oldTouchedConePort P seed {r} ys e.val ∧ InLogicalPort ban e (logicalPrivateReroot ban e c) ∧
    ordinaryPrivateTail ban c.history.back≠[] ∧
      ∀ f∈(physicalCall c).focus,f∉seed ∧ F.nearestCore f=e.val
  let Good (c : Call Root g os B) := Inside c ∨ Outside c
  have hBase : ReadyGood Good (({r} : Set (Call Root g os B)),(∅ : Set (Call Root g os B×Address Root g os B))) := by
    refine ⟨?_,by simp⟩
    intro c he
    have hE : c=r := he
    subst c
    exact Or.inl ⟨.root rfl,hr,by simp [hRootWord.1,ordinaryPrivateTail]⟩
  have hLocalP : Causal P.next ({r},∅) ys := hLocal
  have hScope := hLocalP.good_callers (G:=Good) hBase (by
    intro c o hi hg
    have hi0 := hSub hi
    have hCat := (h.invoked_face_known P hi0).1
    obtain ⟨f,hf,hfT⟩ := (P.sound c o hCat).2.2
    have hFT := mem_faceEdges.mpr hfT
    have hTab := (hBan _ (List.mem_toFinset.mp o.2.property))
    have hEq := (catalog_mem.mp hCat).1
    rcases o with ⟨d,u⟩
    change d=c at hEq
    subst d
    by_cases hn : u.val∈ban
    · rcases hg with ⟨hRoute,_,_⟩|⟨_,_,_,_,hO⟩
      · refine Or.inl ⟨.next hRoute hi (hTab.mp hn),?_,ordinaryPrivateTail_named_next_empty ban _ hn⟩
        intro a ha
        exact hTab.mp hn ((Finset.mem_sdiff.mp ((P.childFocus c (c,u) hCat) ▸ ha)).1)
      · exact ((hO f hf).1 (hTab.mp hn hFT)).elim
    · obtain ⟨a,_,hFace,hChild⟩ := hA.2.1 c (c,u) hi0 (fun h=>hn (hTab.mpr h))
      have hParent := hHead.2 c (c,u) hi
      have hCap := hDepth c (c,u) hi
      have hNE := ordinaryPrivateTail_offcore_next_nonempty ban (c,u) hn hB
      rcases hg with ⟨hRoute,hI,hStart⟩|⟨e,hTouch,hPriv,hOut,hLane⟩
      · have hfS := hI hf
        let e : HostEdge g := ⟨f,hHost _ (List.mem_toFinset.mp u.property) hFT⟩
        have hfC : f∈F.core := hF.symm ▸ hfS
        have ha : a=f := (hFace f hFT).symm.trans (F.nearestCore_identity hfC)
        have hw := actual_ordinary_candidate_intersection_at_private_start hinit ban e (c,u) hAll
          (fun h=>hn (hTab.mpr h)) hI hStart hf hFT
        have hCat' := (logicalPrivateAddress_catalog_iff ban e (c,u) hn hParent hw).mpr hCat
        have hRoot : InLogicalPort ban e (logicalPrivateReroot ban e c) := by
          rw [logicalPrivateReroot_at_start ban e c hStart]
          exact .root
        refine Or.inr ⟨e,⟨c,hRoute,hf⟩,?_,hNE,?_⟩
        · change InLogicalPort ban e (logicalPrivateReroot ban e (nextCall (c,u)))
          rw [logicalPrivateReroot_nextCall ban e (c,u) hn hCap hw]
          exact .child hRoot hCat'
        · intro f hf
          exact ⟨(hChild f hf).1,(hChild f hf).2.trans ha⟩
      · have he : a=e.val := (hFace f hFT).symm.trans (hLane f hf).2
        have hw : ∀ z : HostEdge g,z.val∈u.val.edges →
            (z.val∈(physicalCall c).focus ↔ z.val∈physicalFocus (logicalPrivateReroot ban e c).focus) := by
          rw [logicalPrivateReroot_focus_after_start ban e c hOut]; simp [physicalCall]
        have hCat' := (logicalPrivateAddress_catalog_iff ban e (c,u) hn hParent hw).mpr hCat
        refine Or.inr ⟨e,hTouch,?_,hNE,?_⟩
        · change InLogicalPort ban e (logicalPrivateReroot ban e (nextCall (c,u)))
          rw [logicalPrivateReroot_nextCall ban e (c,u) hn hCap hw]
          exact .child hPriv hCat'
        · intro f hf
          exact ⟨(hChild f hf).1,(hChild f hf).2.trans he⟩)
  intro c o ho hn
  have hCat := (h.read_focus_known_at_end P (hSub ho)).1
  obtain ⟨f,hf,hfT⟩ := (P.sound c o hCat).2.2
  have hTab := (hBan _ (List.mem_toFinset.mp o.2.property))
  have hEq := (catalog_mem.mp hCat).1
  have hParent := hHead.1 c o ho
  have hCl := hScope.1 c o ho
  rcases o with ⟨d,u⟩
  change d=c at hEq
  subst d
  rcases hCl with ⟨hRoute,hI,hStart⟩|⟨e,hTouch,hPriv,hOut,_⟩
  · let e : HostEdge g := ⟨f,hHost _ (List.mem_toFinset.mp u.property) (mem_faceEdges.mpr hfT)⟩
    have hw := actual_ordinary_candidate_intersection_at_private_start hinit ban e (c,u) hAll
      (fun h=>hn (hTab.mpr h)) hI hStart hf (mem_faceEdges.mpr hfT)
    refine ⟨e,⟨c,hRoute,hf⟩,?_,(logicalPrivateAddress_catalog_iff ban e (c,u) hn hParent hw).mpr hCat⟩
    rw [logicalPrivateReroot_at_start ban e c hStart]
    exact .root
  · have hw : ∀ z : HostEdge g,z.val∈u.val.edges →
          (z.val∈(physicalCall c).focus ↔ z.val∈physicalFocus (logicalPrivateReroot ban e c).focus) := by
        rw [logicalPrivateReroot_focus_after_start ban e c hOut]; simp [physicalCall]
    exact ⟨e,hTouch,hPriv,(logicalPrivateAddress_catalog_iff ban e (c,u) hn hParent hw).mpr hCat⟩

end
end JSP960.TrueFourCycle

