module

public import TrueFourCycleNativeRoutedCoreBits
@[expose] public section

/-! On an induced core, raw chronological reach transfers from the
old physical-address logical presentation to the correctly routed
occurrence presentation. Thus a common routed cutoff can certify
old-format declared active paths, not merely their verdicts. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

theorem logical_marker_of_private_position (seed : Finset Edge) (ban : Finset Offer) (e : HostEdge g)
    (o : Address Root g os B) (hOff : o.2.val∉ban) (hPort : logicalSeedPort seed ban o=some e) :
    logicalMarkerOf seed ban o=.inr (e,logicalPrivateAddress ban e o hOff) :=
  congrArg Prod.fst (scoped_private_clock_when_port_known seed ban e o hOff hPort ())

set_option maxHeartbeats 2700000 in
theorem logical_private_raw_reach_routes_true_tag
    (seed : Finset Edge) (ban : Finset Offer) (e : HostEdge g)
    (get : EffectiveScopedBase g os B ban→ℝ)
    (k : ℕ) (c : Call Root g os B) (t : ℝ)
    (hCap : k+c.history.back.length≤B)
    (hHd : c.history.back.head?=c.parent)
    (hOut : ordinaryPrivateTail ban c.history.back≠[])
    (hPort : ∀ a : OfferType os,logicalSeedPort seed ban (c,a)=some e)
    (hReach : RawReach (get∘logicalMarkerOf seed ban) (logicalEffectiveCatalog ban) nextCall k c t) :
    RawReach (get∘realRoutedEffectiveKey (Root:=Root) ban) (realRoutedEffectiveCatalogue ban)
      (realRoutedEffectiveNext ban) k (.inr (e,logicalPrivateReroot ban e c)) t := by
  classical
  induction k generalizing c t with
  | zero => exact trivial
  | succ k IH =>
    obtain ⟨o,ho,hTime,hChild⟩ := hReach
    have ho' : o∈catalog c ∧ o.2.val∉ban := by simpa [logicalEffectiveCatalog,hOut] using ho
    have he := (catalog_mem.mp ho'.1).1
    rcases o with ⟨j,u⟩
    change j=c at he
    subst j
    have hU : u.val∉ban := ho'.2
    let y := logicalPrivateAddress ban e (c,u) hU
    have hy : y∈catalog (logicalPrivateReroot ban e c) :=
      (private_effective_catalog_membership ban e c hHd hOut u hU).mpr ho
    have hTimeEq : (get∘logicalMarkerOf seed ban) (c,u) =
        (get∘realRoutedEffectiveKey (Root:=Root) ban) (.inr (e,y)) :=
      congrArg get (logical_marker_of_private_position seed ban e (c,u) hU (hPort u))
    have hLen : c.history.back.length<B := by omega
    have hGo := private_full_depth_child_receiver ban e c u hU hLen hOut
    have hPush : (nextCall (c,u)).history.back=u::c.history.back := History.push_back_of_lt _ _ hLen
    have hCap' : k+(nextCall (c,u)).history.back.length≤B := by
      rw [hPush,List.length_cons]
      omega
    have hHead : (nextCall (c,u)).history.back.head?=(nextCall (c,u)).parent := by
      rw [hPush,List.head?_cons]
      rfl
    have hP (a : OfferType os) : logicalSeedPort seed ban (nextCall (c,u),a)=some e :=
      (logicalSeedPort_along_private_child seed ban (c,u) hU hLen a).trans (hPort u)
    have hf := IH (nextCall (c,u)) ((get∘logicalMarkerOf seed ban) (c,u)) hCap' hHead
      (ordinaryPrivateTail_offcore_next_nonempty ban (c,u) hU (by omega)) hP hChild
    rw [hGo,hTimeEq] at hf
    exact ⟨.inr (e,y),List.mem_map.mpr ⟨y,hy,rfl⟩,hTimeEq ▸ hTime,hf⟩

set_option maxHeartbeats 4200000 in
theorem induced_logical_core_raw_reach_routes_true_tag
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (get : EffectiveScopedBase g os B ban→ℝ)
    (k : ℕ) (c : Call Root g os B) (t : ℝ)
    (hSup : supportedFocus c) (hF : (physicalCall c).focus⊆seed)
    (hW : ordinaryPrivateTail ban c.history.back=[])
    (hCap : k+c.history.back.length≤B)
    (hReach : RawReach (get∘logicalMarkerOf seed ban) (logicalEffectiveCatalog ban) nextCall k c t) :
    RawReach (get∘realRoutedEffectiveKey (Root:=Root) ban) (realRoutedEffectiveCatalogue ban)
      (realRoutedEffectiveNext ban) k (.inl c) t := by
  classical
  let P := actualPresentation Root g os B hinit
  have hw : ∀ T∈os.toFinset,Eligible g T := fun T hT=>hinit T (List.mem_toFinset.mp hT)
  let q := get∘logicalMarkerOf (Root:=Root) seed ban
  let r := get∘realRoutedEffectiveKey (Root:=Root) ban
  induction k generalizing c t with
  | zero => exact trivial
  | succ k IH =>
    obtain ⟨o,ho,hTime,hChild⟩ := hReach
    have ho' : o∈catalog c := by simpa [logicalEffectiveCatalog,hW] using ho
    have he := (catalog_mem.mp ho').1
    rcases o with ⟨j,u⟩
    change j=c at he
    subst j
    let p := realRoutedCoreAddress ban (c,u)
    have hP : p∈realRoutedEffectiveCatalogue ban (.inl c) := List.mem_map.mpr ⟨(c,u),ho',rfl⟩
    have hEq : q (c,u)=r p := (congrArg get
      (routed_effective_core_address_matches_clean_induced_key hw seed seen ban hAll hBan c hSup hF hW u ho')).symm
    have hLen : c.history.back.length<B := by omega
    have hPush : (nextCall (c,u)).history.back=u::c.history.back := History.push_back_of_lt _ _ hLen
    have hCap' : k+(nextCall (c,u)).history.back.length≤B := by
      rw [hPush,List.length_cons]
      omega
    refine ⟨p,hP,?_,?_⟩
    · change r p < t
      rwa [←hEq]
    change RawReach r (realRoutedEffectiveCatalogue ban) (realRoutedEffectiveNext ban) k
      (realRoutedEffectiveNext ban p) (r p)
    by_cases hU : u.val∈ban
    · have hTag : p=.inl (c,u) := by simp [p,realRoutedCoreAddress,hU]
      have hF' : (physicalCall (nextCall (c,u))).focus⊆seed := by
        change (P.data (P.next (c,u))).focus⊆_
        rw [P.childFocus c (c,u) ho']
        exact Finset.sdiff_subset.trans ((hBan _ (List.mem_toFinset.mp u.property)).mp hU)
      have hf := IH (nextCall (c,u)) (q (c,u)) (eager_child_supported c u) hF'
        (ordinaryPrivateTail_named_next_empty ban (c,u) hU) hCap' hChild
      rw [hTag,realRoutedEffectiveNext,←hTag,←hEq]
      exact hf
    · obtain ⟨e,he,hArm,hOwner,hUnique⟩ := effective_first_owner_is_the_true_focus hw c hSup u ho'
      have hTag : p=.inr (e,effectiveEntryAddress ban e u hU) := by
        simp [p,realRoutedCoreAddress,hU,hOwner]
      have hSeedPort : logicalSeedPort seed ban (c,u)=some e := by
        have hHost : faceEdges u.val⊆g.toFinset := fun z hz=>
          List.mem_toFinset.mpr ((eligible_iff_edges.mp (hw _ u.property)) z (mem_faceEdges.mp hz))
        have hOff : ¬faceEdges u.val⊆seed := fun h=>hU ((hBan _ (List.mem_toFinset.mp u.property)).mpr h)
        have hFirst : earliestLogicalFace ban (c,u)=u.val := by simp [earliestLogicalFace,hW]
        exact logicalSeedPort_unique_when_present hAll ban (c,u) (hFirst.symm ▸ hHost)
          (hFirst.symm ▸ hOff) e (hF ((physicalFocus_mem_iff c e).mpr he)) (hFirst.symm ▸ hArm)
      have hRoot : logicalPrivateReroot ban e (nextCall (c,u))=
          nextCall (effectiveEntryAddress ban e u hU) := by
        obtain ⟨f,hf,hfT,_,_,hR⟩ := effective_initial_re_root_has_actual_focus_even_if_preplant_not_induced
          hw c hSup ban u ho' hU hW hLen
        rwa [hUnique f hf hfT] at hR
      have hHead : (nextCall (c,u)).history.back.head?=(nextCall (c,u)).parent := by
        rw [hPush,List.head?_cons]
        rfl
      have hPort (x : OfferType os) : logicalSeedPort seed ban (nextCall (c,u),x)=some e :=
        (logicalSeedPort_along_private_child seed ban (c,u) hU hLen x).trans hSeedPort
      have hf := logical_private_raw_reach_routes_true_tag seed ban e get k (nextCall (c,u))
        (q (c,u)) hCap' hHead (ordinaryPrivateTail_offcore_next_nonempty ban (c,u) hU (by omega)) hPort hChild
      rw [hRoot,hEq] at hf
      simpa only [hTag,realRoutedEffectiveNext] using hf

end
end JSP960.TrueFourCycle
