module

public import TrueFourCycleNativePrivateEffectiveContinuation
@[expose] public section

/-! Actual effective split at a core caller: one independent
singleton occurrence tape for each resource, plus its explicitly
scheduled core factors. The identity is valid for all scoped
assignments, even when an unused physical replay would have an
additional collision. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}

def privatePortPriority (ban : Finset Offer) (e : HostEdge g)
    (x : ScopeKeys g os B ban Rep→ℝ) (rep : Offer→Rep)
    (a : Address Unit g (trimOffers os ban) B) : ℝ :=
  x (.inr (e,a),rep a.2.val)

set_option maxHeartbeats 2600000 in
theorem logical_effective_first_private_child
    (hinit : ∀ T∈os,Eligible g T) (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (hAll : within seen g.toFinset=seed) (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (e : HostEdge g) (o : Address Root g os B) (ho : o.2.val∉ban)
    (hE : e∈o.1.focus) (hFace : e.val∈faceEdges o.2.val)
    (hFocus : (physicalCall o.1).focus⊆seed)
    (hWord : ordinaryPrivateTail ban o.1.history.back=[])
    (x : ScopeKeys g os B ban Rep→ℝ) (rep : Offer→Rep)
    (k : ℕ) (hCap : k+1+o.1.history.back.length≤B) :
    let get := fun a : Address Root g os B=>x (predictableScopedReplayClock seed ban a (rep a.2.val))
    let priv := privatePortPriority ban e x rep
    let a := logicalPrivateAddress ban e o ho
    get o=priv a ∧
      (timed get (logicalEffectiveCatalog ban) nextCall k (nextCall o) (get o)).2 =
      (timed priv catalog nextCall k (nextCall a) (priv a)).2 := by
  classical
  intro get priv a
  have heFocus : e.val∈(physicalCall o.1).focus := Finset.mem_map.mpr ⟨e,hE,rfl⟩
  have heSeed := hFocus heFocus
  have hT := List.mem_toFinset.mp o.2.property
  have hOff : ¬faceEdges o.2.val⊆seed := fun h=>ho ((hBan _ hT).mpr h)
  have hHost : faceEdges o.2.val⊆g.toFinset :=
    fun f hf=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit _ hT)) _ (mem_faceEdges.mp hf))
  have hEarliest : earliestLogicalFace ban o=o.2.val := by simp [earliestLogicalFace,hWord]
  have heP : logicalSeedPort seed ban o=some e :=
    logicalSeedPort_unique_when_present hAll ban o (hEarliest.symm ▸ hHost) (hEarliest.symm ▸ hOff)
      e heSeed (hEarliest.symm ▸ hFace)
  have hTime : get o=priv a :=
    congrArg x (scoped_private_clock_when_port_known seed ban e o ho heP (rep o.2.val))
  have hFront := actual_ordinary_candidate_intersection_at_private_start hinit ban e o hAll
    hOff hFocus hWord heFocus hFace
  have hLen : o.1.history.back.length<B := by omega
  have hNext : logicalPrivateReroot ban e (nextCall o)=nextCall a :=
    logicalPrivateReroot_nextCall ban e o ho hLen hFront
  have hPush : (nextCall o).history.back=o.2::o.1.history.back := History.push_back_of_lt _ _ hLen
  have hHead : (nextCall o).history.back.head?=(nextCall o).parent := by rw [hPush,List.head?_cons]; rfl
  have hCapacity : k+(nextCall o).history.back.length≤B := by rw [hPush,List.length_cons]; omega
  have hOutside := ordinaryPrivateTail_offcore_next_nonempty ban o ho (by omega)
  have hPort (u : OfferType os) : logicalSeedPort seed ban (nextCall o,u)=some e :=
    (logicalSeedPort_along_private_child seed ban o ho hLen u).trans heP
  refine ⟨hTime,?_⟩
  have hR := logical_effective_outside_is_private_occurrence_scanner seed ban e x rep k (nextCall o)
    (get o) hCapacity hHead hOutside hPort
  change (timed get (logicalEffectiveCatalog ban) nextCall k (nextCall o) (get o)).2 =
    (timed priv catalog nextCall k (logicalPrivateReroot ban e (nextCall o)) (get o)).2 at hR
  rw [hNext] at hR
  simpa only [hTime] using hR

set_option maxHeartbeats 4400000 in
theorem logical_effective_core_call_splits_into_singletons_and_named_children
    (hinit : ∀ T∈os,Eligible g T) (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (hAll : within seen g.toFinset=seed) (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (c : Call Root g os B) (hFocus : (physicalCall c).focus⊆seed)
    (hHead : c.history.back.head?=c.parent) (hWord : ordinaryPrivateTail ban c.history.back=[])
    (x : ScopeKeys g os B ban Rep→ℝ) (rep : Offer→Rep)
    (k : ℕ) (hCap : k+1+c.history.back.length≤B) (t : ℝ) :
    let get := fun a : Address Root g os B=>x (predictableScopedReplayClock seed ban a (rep a.2.val))
    let priv := fun e=>privatePortPriority ban e x rep
    (timed get (logicalEffectiveCatalog ban) nextCall (k+1) c t).2=true ↔
      (∀ e∈c.focus,(timed (priv e) catalog nextCall (k+1) (rootCall () {e}) t).2=true) ∧
      (∀ o∈catalog c,o.2.val∈ban → get o<t →
        (timed get (logicalEffectiveCatalog ban) nextCall k (nextCall o) (get o)).2=false) := by
  classical
  intro get priv
  let cat := logicalEffectiveCatalog (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  have hCat : cat c=catalog c := by simp [cat,logicalEffectiveCatalog,hWord]
  have route (e : HostEdge g) (he : e∈c.focus) (u : OfferType os)
      (hu : u.val∉ban) (hf : e.val∈faceEdges u.val) :
      let o := (c,u)
      let a := logicalPrivateAddress ban e o hu
      (a∈catalog (rootCall () {e}) ↔ o∈catalog c) ∧
      get o=priv e a ∧
      (timed get cat nextCall k (nextCall o) (get o)).2 =
        (timed (priv e) catalog nextCall k (nextCall a) (priv e a)).2 := by
    intro o a
    have hHost : e.val∈(physicalCall c).focus := Finset.mem_map.mpr ⟨e,he,rfl⟩
    have hn : ¬faceEdges u.val⊆seed := fun h=>hu ((hBan _ (List.mem_toFinset.mp u.property)).mpr h)
    have hw := actual_ordinary_candidate_intersection_at_private_start hinit ban e o hAll hn hFocus
      hWord hHost hf
    refine ⟨?_,logical_effective_first_private_child hinit seed seen ban hAll hBan e o hu he hf
      hFocus hWord x rep k hCap⟩
    exact (logicalPrivateReroot_at_start ban e c hWord) ▸
      logicalPrivateAddress_catalog_iff ban e o hu hHead hw
  change (timed get cat nextCall (k+1) c t).2=true ↔ _
  rw [timed_succ_bit_iff_all_earlier_reject,hCat]
  constructor
  · intro h
    refine ⟨?_,fun o ho _ ht=>h o ho ht⟩
    intro e he
    rw [timed_succ_bit_iff_all_earlier_reject]
    intro a ha ht
    have hCA := (catalog_mem.mp ha).1
    let u := thinType ban a.2
    have hu := ((mem_trim_iff os ban a.2.val).mp (List.mem_toFinset.mp a.2.property)).2
    obtain ⟨f,hf,hfT⟩ := (catalog_mem.mp ha).2.2
    have hfEq : f=e.val := by simpa [physicalCall,rootCall,physicalFocus] using hf
    have heT : e.val∈faceEdges u.val := hfEq ▸ mem_faceEdges.mpr hfT
    have hEq : logicalPrivateAddress ban e (c,u) hu=a := Prod.ext
      ((logicalPrivateReroot_at_start ban e c hWord).trans hCA.symm) (Subtype.ext rfl)
    have hR := route e he u hu heT
    dsimp only at hR
    rw [hEq] at hR
    exact hR.2.2.symm.trans (h _ (hR.1.mp ha) (hR.2.1.symm ▸ ht))
  · rintro ⟨hPriv,hNamed⟩ o ho ht
    by_cases hB : o.2.val∈ban
    · exact hNamed _ ho hB ht
    · have hoC := (catalog_mem.mp ho).1
      obtain ⟨f,hf,hfT⟩ := (catalog_mem.mp ho).2.2
      obtain ⟨e,he,heq⟩ := Finset.mem_map.mp hf
      rcases o with ⟨r,u⟩
      change r=c at hoC
      subst r
      have hf' : e.val∈faceEdges u.val := by
        have heq' : e.val=f := heq
        rw [heq']
        exact mem_faceEdges.mpr hfT
      have hR := route e he u hB hf'
      dsimp only at hR
      exact hR.2.2.trans ((timed_succ_bit_iff_all_earlier_reject _ _ _ _ _ _).mp
        (hPriv e he) _ (hR.1.mpr ho) (hR.2.1 ▸ ht))

end
end JSP960.TrueFourCycle

