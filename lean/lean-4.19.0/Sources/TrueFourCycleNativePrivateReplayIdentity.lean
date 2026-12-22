module

public import TrueFourCycleNativeTaggedOverlapCode
@[expose] public section

/-! In a genuine effective call, an ordinary private word and its
attachment determine the exact caller, including both physical spokes
and its omitted parent. This stays true after the diagnostic: extra
physical adjacencies cannot turn an old coordinate into a new owner. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

def EffectiveReplayedPort (seed : Finset Edge) (ban : Finset Offer) (c : Call Root g os B) : Prop :=
  (ordinaryPrivateTail ban c.history.back=[] ∧ (physicalCall c).focus⊆seed) ∨
    (ordinaryPrivateTail ban c.history.back≠[] ∧
      ∃ e : HostEdge g,
        (∀ T : OfferType os,logicalSeedPort seed ban (c,T)=some e) ∧
        logicalPrivateReroot ban e c=
          backwardReplayCaller (rootCall () {e}) (ordinaryPrivateTail ban c.history.back))

theorem ordinary_tail_at_effective_child (ban : Finset Offer) (o : Address Root g os B)
    (hOff : o.2.val∉ban) (hLen : o.1.history.back.length<B) :
    ordinaryPrivateTail ban (nextCall o).history.back=
      trimmedPresentType ban o.2 hOff::ordinaryPrivateTail ban o.1.history.back := by
  have hPush : (nextCall o).history.back=o.2::o.1.history.back := History.push_back_of_lt _ _ hLen
  rw [hPush,ordinaryPrivateTail,dite_eq_right hOff]

set_option maxHeartbeats 4200000 in
theorem effective_replayed_port_preserved
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (c : Call Root g os B) (hState : EffectiveReplayedPort seed ban c)
    (o : Address Root g os B) (ho : o∈logicalEffectiveCatalog ban c)
    (hLen : o.1.history.back.length<B) :
    EffectiveReplayedPort seed ban (nextCall o) := by
  classical
  have hCat := logical_effective_catalog_subset_raw ban c ho
  have hId := (catalog_mem.mp hCat).1
  let P := actualPresentation Root g os B hinit
  by_cases hp : o.2.val∈ban
  · left
    refine ⟨ordinaryPrivateTail_named_next_empty ban o hp,?_⟩
    have hF := P.childFocus c o hCat
    change (physicalCall (nextCall o)).focus=faceEdges o.2.val\(physicalCall c).focus at hF
    rw [hF]
    exact Finset.sdiff_subset.trans ((hBan _ (List.mem_toFinset.mp o.2.property)).mp hp)
  · right
    refine ⟨ordinaryPrivateTail_offcore_next_nonempty ban o hp (by omega),?_⟩
    have hNew := ordinary_tail_at_effective_child ban o hp hLen
    have hAsm : ∀ e : HostEdge g,logicalSeedPort seed ban o=some e →
        logicalPrivateReroot ban e o.1=backwardReplayCaller (rootCall () {e})
          (ordinaryPrivateTail ban o.1.history.back) →
        logicalPrivateReroot ban e (nextCall o)=nextCall (logicalPrivateAddress ban e o hp) →
        (∀ T : OfferType os,logicalSeedPort seed ban (nextCall o,T)=some e) ∧
        logicalPrivateReroot ban e (nextCall o)=
          backwardReplayCaller (rootCall () {e}) (ordinaryPrivateTail ban (nextCall o).history.back) := by
      intro e hE hOld hNext
      refine ⟨fun T=>(logicalSeedPort_along_private_child seed ban o hp hLen T).trans hE,?_⟩
      rw [hNext,hNew,backwardReplayCaller]
      exact congrArg nextCall (Prod.ext hOld rfl)
    rcases hState with ⟨hW,hFocus⟩ | ⟨hW,e,hE,hR⟩
    · obtain ⟨f,hf,hFace⟩ := (catalog_mem.mp hCat).2.2
      let e : HostEdge g := ⟨f,List.mem_toFinset.mpr (P.focusInHost c f hf)⟩
      have hT := List.mem_toFinset.mp o.2.property
      have hN : ¬faceEdges o.2.val⊆seed := fun h=>hp ((hBan _ hT).mpr h)
      have hW' : ordinaryPrivateTail ban o.1.history.back=[] := hId.symm ▸ hW
      have hF : (physicalCall o.1).focus⊆seed := hId.symm ▸ hFocus
      have hf' : e.val∈(physicalCall o.1).focus := hId.symm ▸ hf
      have heq : earliestLogicalFace ban o=o.2.val := by simp [earliestLogicalFace,hW']
      have hHost : faceEdges o.2.val⊆g.toFinset := fun f hf'=>
        List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit _ hT)) f (mem_faceEdges.mp hf'))
      have hPort := logicalSeedPort_unique_when_present hAll ban o (heq.symm ▸ hHost)
        (heq.symm ▸ hN) e (hFocus hf) (heq.symm ▸ mem_faceEdges.mpr hFace)
      have hFront := actual_ordinary_candidate_intersection_at_private_start hinit ban e o
        hAll hN hF hW' hf' (mem_faceEdges.mpr hFace)
      refine ⟨e,hAsm e hPort ?_ (logicalPrivateReroot_nextCall ban e o hp hLen hFront)⟩
      rw [hW',backwardReplayCaller,logicalPrivateReroot_at_start _ _ _ hW']
    · have hW' : ordinaryPrivateTail ban o.1.history.back≠[] := hId.symm ▸ hW
      have hEq : (c,o.2)=o := Prod.ext hId.symm rfl
      have hR' : logicalPrivateReroot ban e o.1=backwardReplayCaller (rootCall () {e})
        (ordinaryPrivateTail ban o.1.history.back) := hId.symm ▸ hR
      exact ⟨e,hAsm e (hEq ▸ hE o.2) hR' (by
        obtain ⟨x,T⟩ := o
        exact private_full_depth_child_receiver ban e x T hp hLen hW')⟩

theorem equal_attachment_and_word_give_equal_private_caller
    (seed : Finset Edge) (ban : Finset Offer)
    (c d : Call Root g os B) (e : HostEdge g)
    (hc : EffectiveReplayedPort seed ban c) (hd : EffectiveReplayedPort seed ban d)
    (hc' : ordinaryPrivateTail ban c.history.back≠[])
    (hWord : ordinaryPrivateTail ban c.history.back=ordinaryPrivateTail ban d.history.back)
    (u : OfferType os)
    (hec : logicalSeedPort seed ban (c,u)=some e) (hed : logicalSeedPort seed ban (d,u)=some e) :
    logicalPrivateReroot ban e c=logicalPrivateReroot ban e d := by
  rcases hc with ⟨hC,_⟩|⟨_,e₁,hE₁,hR₁⟩
  · exact (hc' hC).elim
  rcases hd with ⟨hD,_⟩|⟨_,e₂,hE₂,hR₂⟩
  · exact (hc' (hWord.trans hD)).elim
  have h₁ := Option.some.inj (hec.symm.trans (hE₁ u))
  have h₂ := Option.some.inj (hed.symm.trans (hE₂ u))
  rw [h₁,hR₁,hWord,←h₁,h₂,←hR₂]

end
end JSP960.TrueFourCycle

