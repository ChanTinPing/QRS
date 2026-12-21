module

public import TrueFourCycleNativeRoutedEffective
@[expose] public section

/-! The explicit entry routing agrees with the previous scoped
effective evaluator on every induced preplant, at all finite
depths not exceeding the logical address capacity. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

theorem routed_effective_private_branch_reads_the_tagged_tape
    (ban : Finset Offer) (get : EffectiveScopedBase g os B ban→ℝ)
    (e : HostEdge g) (c : Call Unit g (trimOffers os ban) B) (k : ℕ) (t : ℝ) :
    (timed (get∘realRoutedEffectiveKey (Root:=Root) ban) (realRoutedEffectiveCatalogue ban)
      (realRoutedEffectiveNext ban) k (.inr (e,c)) t).2 =
      (timed (fun a=>get (.inr (e,a))) catalog nextCall k c t).2 := by
  induction k generalizing c t with
  | zero => rfl
  | succ k ih =>
    apply Bool.eq_iff_iff.mpr
    rw [timed_succ_bit_iff_all_earlier_reject,timed_succ_bit_iff_all_earlier_reject]
    simp only [realRoutedEffectiveCatalogue,List.forall_mem_map,Function.comp_apply,
      realRoutedEffectiveKey,realRoutedEffectiveNext,ih]

set_option maxHeartbeats 4300000 in
theorem routed_effective_bits_equal_original_on_induced_core
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (get : EffectiveScopedBase g os B ban→ℝ)
    (k : ℕ) (c : Call Root g os B) (t : ℝ)
    (hSup : supportedFocus c) (hF : (physicalCall c).focus⊆seed)
    (hW : ordinaryPrivateTail ban c.history.back=[])
    (hCap : k+c.history.back.length≤B) :
    (timed (get∘logicalMarkerOf seed ban) (logicalEffectiveCatalog ban) nextCall k c t).2 =
    (timed (get∘realRoutedEffectiveKey (Root:=Root) ban) (realRoutedEffectiveCatalogue ban)
      (realRoutedEffectiveNext ban) k (.inl c) t).2 := by
  classical
  let P := actualPresentation Root g os B hinit
  have hw : ∀ T∈os.toFinset,Eligible g T := fun T hT=>hinit T (List.mem_toFinset.mp hT)
  let q := get∘logicalMarkerOf (Root:=Root) seed ban
  let r := get∘realRoutedEffectiveKey (Root:=Root) ban
  induction k generalizing c t with
  | zero => rfl
  | succ k ih =>
    have hLen : c.history.back.length<B := by omega
    have hChild (o : Address Root g os B) (ho : o∈catalog c) :
        let a := realRoutedCoreAddress ban o
        q o=r a ∧
          (timed q (logicalEffectiveCatalog ban) nextCall k (nextCall o) (q o)).2 =
            (timed r (realRoutedEffectiveCatalogue ban) (realRoutedEffectiveNext ban)
              k (realRoutedEffectiveNext ban a) (r a)).2 := by
      intro a
      have hOwn := (catalog_mem.mp ho).1
      rcases o with ⟨b,T⟩
      change b=c at hOwn
      subst b
      have hKey := routed_effective_core_address_matches_clean_induced_key hw seed seen ban hAll hBan
        c hSup hF hW T ho
      have hT : q (c,T)=r a := (congrArg get hKey).symm
      refine ⟨hT,?_⟩
      have hPush : (nextCall (c,T)).history.back=T::c.history.back :=
        History.push_back_of_lt _ _ hLen
      have hCap' : k+(nextCall (c,T)).history.back.length≤B := by
        rw [hPush,List.length_cons]
        omega
      by_cases hB : T.val∈ban
      · have hEq : a=.inl (c,T) := by simp [a,realRoutedCoreAddress,hB]
        have hF' : (physicalCall (nextCall (c,T))).focus⊆seed := by
          change (P.data (P.next (c,T))).focus⊆_
          rw [P.childFocus c (c,T) ho]
          exact Finset.sdiff_subset.trans ((hBan _ (List.mem_toFinset.mp T.property)).mp hB)
        rw [hEq,realRoutedEffectiveNext,←hEq,←hT]
        exact ih _ _ (eager_child_supported c T) hF'
          (ordinaryPrivateTail_named_next_empty ban (c,T) hB) hCap'
      · obtain ⟨e,he,hTE,hOwner,hUniq⟩ := effective_first_owner_is_the_true_focus hw c hSup T ho
        have hE : logicalSeedPort seed ban (c,T)=some e := by
          have hHost : faceEdges T.val⊆g.toFinset := fun a ha=>
            List.mem_toFinset.mpr ((eligible_iff_edges.mp (hw _ T.property)) a (mem_faceEdges.mp ha))
          have hN : ¬faceEdges T.val⊆seed := fun h=>hB ((hBan _ (List.mem_toFinset.mp T.property)).mpr h)
          have hFirst : earliestLogicalFace ban (c,T)=T.val := by simp [earliestLogicalFace,hW]
          exact logicalSeedPort_unique_when_present hAll ban (c,T) (hFirst.symm ▸ hHost) (hFirst.symm ▸ hN)
            e (hF ((physicalFocus_mem_iff c e).mpr he)) (hFirst.symm ▸ hTE)
        have ha : a=.inr (e,effectiveEntryAddress ban e T hB) := by
          simp [a,realRoutedCoreAddress,hB,hOwner]
        have hRoot : logicalPrivateReroot ban e (nextCall (c,T))=nextCall (effectiveEntryAddress ban e T hB) := by
          obtain ⟨f,hf,hfT,_,_,hR⟩ := effective_initial_re_root_has_actual_focus_even_if_preplant_not_induced
            hw c hSup ban T ho hB hW hLen
          rwa [hUniq f hf hfT] at hR
        have hNew := ordinaryPrivateTail_offcore_next_nonempty ban (c,T) hB (by omega)
        have hPort (A : OfferType os) : logicalSeedPort seed ban (nextCall (c,T),A)=some e :=
          (logicalSeedPort_along_private_child seed ban (c,T) hB hLen A).trans hE
        have hHd : (nextCall (c,T)).history.back.head?=(nextCall (c,T)).parent := by
          rw [hPush,List.head?_cons]
          rfl
        have hAssay := logical_effective_outside_is_private_occurrence_scanner seed ban e
          (fun p : ScopeKeys g os B ban Unit=>get p.1) (fun _=>()) k (nextCall (c,T)) (q (c,T))
          hCap' hHd hNew hPort
        change (timed q (logicalEffectiveCatalog ban) nextCall k (nextCall (c,T)) (q (c,T))).2 =
          (timed (fun a=>get (.inr (e,a))) catalog nextCall k
            (logicalPrivateReroot ban e (nextCall (c,T))) (q (c,T))).2 at hAssay
        rw [ha,realRoutedEffectiveNext,←ha,←hT]
        exact (hAssay.trans (by rw [hRoot])).trans
          (routed_effective_private_branch_reads_the_tagged_tape (Root:=Root) ban get e _ k _).symm
    have hCat : logicalEffectiveCatalog ban c=catalog c := by simp [logicalEffectiveCatalog,hW]
    apply Bool.eq_iff_iff.mpr
    rw [timed_succ_bit_iff_all_earlier_reject,timed_succ_bit_iff_all_earlier_reject,hCat]
    change (∀ o∈catalog c, q o<t→(timed q _ _ k (nextCall o) (q o)).2=false) ↔
      ∀ a∈(catalog c).map (realRoutedCoreAddress ban),r a<t→
        (timed r _ _ k (realRoutedEffectiveNext ban a) (r a)).2=false
    constructor
    · intro h a ha ht
      obtain ⟨o,ho,rfl⟩ := List.mem_map.mp ha
      exact (hChild o ho).2.symm.trans (h o ho ((hChild o ho).1.symm ▸ ht))
    · intro h o ho ht
      exact (hChild o ho).2.trans (h (realRoutedCoreAddress ban o)
        (List.mem_map.mpr ⟨o,ho,rfl⟩) ((hChild o ho).1 ▸ ht))

end
end JSP960.TrueFourCycle

