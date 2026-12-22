module

public import TrueFourCycleNativeNamedBatchProjection
@[expose] public section

/-! Named actual invocations survive the exact induced cone
rerooting, not just the final Boolean. Once a path is routed
to its private side, it can no longer invoke a named row. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline InvocationProgram JSP960.BookPrivateCavity
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {O C K : Type*}

theorem closed_scan_has_no_projected_invokes
    (cat : C→List O) (next : O→C) (get : O→ℝ)
    (kind : O→Option K) (closed : C→Prop)
    (hClosed : ∀ c,closed c→∀ o∈cat c,kind o=none ∧ closed (next o))
    (k : ℕ) (c : C) (t : ℝ) (hC : closed c) :
    projectedInvokes kind (timed get cat next k c t).1=[] := by
  induction k generalizing c t with
  | zero => rfl
  | succ k ih =>
    simp only [timed,projectedInvokes_append,projectedInvokes_map_reads,List.nil_append]
    let xs := ordered get (cat c)
    have step (p : O×ℝ) (hp : p∈xs) :=
      hClosed c hC p.1 (fst_mem_of_ordered hp)
    have batch (ls : List (O×ℝ)) (hLs : ls⊆xs) :
        projectedInvokes kind (timedBatch (fun o v=>timed get cat next k (next o) v) c t ls).1=[] := by
      induction ls with
      | nil => rfl
      | cons p ps ip =>
        obtain ⟨o,v⟩ := p
        have hP := step (o,v) (hLs List.mem_cons_self)
        have hTail := ip (fun p hp=>hLs (List.mem_cons_of_mem _ hp))
        have hChild := ih (next o) v hP.2
        by_cases hV : v<t
        · cases hB : (timed get cat next k (next o) v).2 <;>
          simp only [timedBatch,hV,ite_true,hB,Bool.false_eq_true,ite_false,projectedInvokes_invoke,
            hP.1,Option.toList_none,List.nil_append,projectedInvokes_append,hChild,hTail]
        · simpa only [timedBatch,hV,ite_false] using hTail
    exact batch xs (fun _ h=>h)

variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

def originalNamedInvokeKey (ban : Finset Offer) (o : Address Root g os B) : Option (OfferType os) :=
  if o.2.val∈ban then some o.2 else none

def routedNamedInvokeKey (ban : Finset Offer) :
    RealRoutedEffectiveAddress Root g os ban B→Option (OfferType os)
  | .inl a => some a.2
  | .inr _ => none

set_option maxHeartbeats 15500000 in
theorem routed_named_invocations_equal_original_logical_catalogue
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (get : EffectiveScopedBase g os B ban→ℝ)
    (k : ℕ) (c : Call Root g os B) (t : ℝ)
    (hSup : supportedFocus c) (hF : (physicalCall c).focus⊆seed)
    (hW : ordinaryPrivateTail ban c.history.back=[])
    (hCap : k+c.history.back.length≤B) :
    let q := get∘logicalMarkerOf (Root:=Root) seed ban
    let r := get∘realRoutedEffectiveKey (Root:=Root) ban
    let U := timed q (logicalEffectiveCatalog ban) nextCall k c t
    let W := timed r (realRoutedEffectiveCatalogue ban) (realRoutedEffectiveNext ban) k (.inl c) t
    projectedInvokes (routedNamedInvokeKey ban) W.1=projectedInvokes (originalNamedInvokeKey ban) U.1 ∧
      W.2=U.2 := by
  classical
  intro q r
  let P := actualPresentation Root g os B hinit
  have hw : ∀ T∈os.toFinset,Eligible g T := fun T hT=>hinit T (List.mem_toFinset.mp hT)
  induction k generalizing c t with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have hLen : c.history.back.length<B := by omega
    let M := realRoutedCoreAddress (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let cat := logicalEffectiveCatalog (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let rcat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let rnext := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    have hKey (o : Address Root g os B) (ho : o∈catalog c) : q o=r (M o) := by
      have hOwn := (catalog_mem.mp ho).1
      rcases o with ⟨v,T⟩
      change v=c at hOwn
      subst v
      exact (congrArg get (routed_effective_core_address_matches_clean_induced_key hw seed seen ban
        hAll hBan c hSup hF hW T ho)).symm
    have hMap := ordered_map_with_preserved_catalogue_clocks q r M (catalog c) hKey
    have hStep (p : Address Root g os B×ℝ) (hp : p∈ordered q (catalog c)) :
        routedNamedInvokeKey ban (M p.1)=originalNamedInvokeKey ban p.1 ∧
        (timed r rcat rnext k (rnext (M p.1)) p.2).2=(timed q cat nextCall k (nextCall p.1) p.2).2 ∧
        projectedInvokes (routedNamedInvokeKey ban) (timed r rcat rnext k (rnext (M p.1)) p.2).1 =
          projectedInvokes (originalNamedInvokeKey ban) (timed q cat nextCall k (nextCall p.1) p.2).1 := by
      obtain ⟨⟨c',T⟩,u⟩ := p
      have ho := fst_mem_of_ordered hp
      have hOwn := (catalog_mem.mp ho).1
      change c'=c at hOwn
      subst c'
      have hPush : (nextCall (c,T)).history.back=T::c.history.back := History.push_back_of_lt _ _ hLen
      have hCap' : k+(nextCall (c,T)).history.back.length≤B := by rw [hPush,List.length_cons]; omega
      by_cases hB : T.val∈ban
      · have hPos : M (c,T)=.inl (c,T) := by simp [M,realRoutedCoreAddress,hB]
        have hF' : (physicalCall (nextCall (c,T))).focus⊆seed := by
          change (P.data (P.next (c,T))).focus⊆_
          rw [P.childFocus c (c,T) ho]
          exact Finset.sdiff_subset.trans ((hBan _ (List.mem_toFinset.mp T.property)).mp hB)
        obtain ⟨hProj,hBit⟩ :=
          ih _ u (eager_child_supported c T) hF' (ordinaryPrivateTail_named_next_empty ban (c,T) hB) hCap'
        change routedNamedInvokeKey ban (M (c,T))=originalNamedInvokeKey ban (c,T) ∧ _
        rw [hPos]
        simp only [routedNamedInvokeKey,originalNamedInvokeKey,hB,ite_true]
        exact ⟨trivial,hBit,hProj⟩
      · obtain ⟨e,he,hTE,hOwner,hUniq⟩ := effective_first_owner_is_the_true_focus hw c hSup T ho
        have hE : logicalSeedPort seed ban (c,T)=some e := by
          have hHost : faceEdges T.val⊆g.toFinset := fun a ha=>
            List.mem_toFinset.mpr ((eligible_iff_edges.mp (hw _ T.property)) a (mem_faceEdges.mp ha))
          have hN : ¬faceEdges T.val⊆seed := fun h=>hB ((hBan _ (List.mem_toFinset.mp T.property)).mpr h)
          have hFirst : earliestLogicalFace ban (c,T)=T.val := by simp [earliestLogicalFace,hW]
          exact logicalSeedPort_unique_when_present hAll ban (c,T) (hFirst.symm ▸ hHost) (hFirst.symm ▸ hN)
            e (hF ((physicalFocus_mem_iff c e).mpr he)) (hFirst.symm ▸ hTE)
        have ha : M (c,T)=.inr (e,effectiveEntryAddress ban e T hB) := by
          simp [M,realRoutedCoreAddress,hB,hOwner]
        have hRoot : logicalPrivateReroot ban e (nextCall (c,T))=nextCall (effectiveEntryAddress ban e T hB) := by
          obtain ⟨f,hf,hfT,_,_,hR⟩ := effective_initial_re_root_has_actual_focus_even_if_preplant_not_induced
            hw c hSup ban T ho hB hW hLen
          rwa [hUniq f hf hfT] at hR
        have hNew := ordinaryPrivateTail_offcore_next_nonempty ban (c,T) hB (by omega)
        have hPort (a : OfferType os) : logicalSeedPort seed ban (nextCall (c,T),a)=some e :=
          (logicalSeedPort_along_private_child seed ban (c,T) hB hLen a).trans hE
        have hHd : (nextCall (c,T)).history.back.head?=(nextCall (c,T)).parent := by
          rw [hPush,List.head?_cons]
          rfl
        have hAssay := logical_effective_outside_is_private_occurrence_scanner seed ban e
          (fun p : ScopeKeys g os B ban Unit=>get p.1) (fun _=>()) k (nextCall (c,T)) u
          hCap' hHd hNew hPort
        change (timed q cat nextCall k (nextCall (c,T)) u).2 =
          (timed (fun a=>get (.inr (e,a))) catalog nextCall k
            (logicalPrivateReroot ban e (nextCall (c,T))) u).2 at hAssay
        have hBit := (hAssay.trans (by rw [hRoot])).trans
          (routed_effective_private_branch_reads_the_tagged_tape (Root:=Root) ban get e _ k _).symm
        have eq₁ :
            projectedInvokes (originalNamedInvokeKey ban) (timed q cat nextCall k (nextCall (c,T)) u).1=[] := by
          apply closed_scan_has_no_projected_invokes cat nextCall q (originalNamedInvokeKey ban)
            (fun v=>ordinaryPrivateTail ban v.history.back≠[]) _ k _ u hNew
          intro v hV o ho
          have ho' : o∈catalog v ∧ o.2.val∉ban := by simpa [cat,logicalEffectiveCatalog,hV] using ho
          exact ⟨by simp [originalNamedInvokeKey,ho'.2],
            ordinaryPrivateTail_offcore_next_nonempty ban o ho'.2 (by omega)⟩
        have eq₂ :
            projectedInvokes (routedNamedInvokeKey ban)
              (timed r rcat rnext k (.inr (e,nextCall (effectiveEntryAddress ban e T hB))) u).1=[] := by
          apply closed_scan_has_no_projected_invokes rcat rnext r (routedNamedInvokeKey ban)
            (fun w=>∃ a,w=.inr a) _ k _ u ⟨_,rfl⟩
          intro v hv o ho
          obtain ⟨⟨f,v⟩,rfl⟩ := hv
          obtain ⟨a,_,rfl⟩ := List.mem_map.mp ho
          exact ⟨rfl,⟨_,rfl⟩⟩
        change routedNamedInvokeKey ban (M (c,T))=originalNamedInvokeKey ban (c,T) ∧
          (timed r rcat rnext k (rnext (M (c,T))) u).2=(timed q cat nextCall k (nextCall (c,T)) u).2 ∧ _
        rw [ha]
        simp only [routedNamedInvokeKey,originalNamedInvokeKey,hB,ite_false]
        refine ⟨trivial,hBit.symm,?_⟩
        change projectedInvokes (routedNamedInvokeKey ban)
          (timed r rcat rnext k (.inr (e,nextCall (effectiveEntryAddress ban e T hB))) u).1=_
        rw [eq₁,eq₂]
    have hB := paired_batches_project_named_invokes (originalNamedInvokeKey ban) (routedNamedInvokeKey ban)
      (fun o v=>timed q cat nextCall k (nextCall o) v)
      (fun o v=>timed r rcat rnext k (rnext o) v) M c (.inl c) t (ordered q (catalog c)) hStep
    have hCat : cat c=catalog c := by simp [cat,logicalEffectiveCatalog,hW]
    simp only [timed,projectedInvokes_append,projectedInvokes_map_reads,List.nil_append]
    let f := fun (o : Address Root g os B) v=>timed q cat nextCall k (nextCall o) v
    let f' := fun (o : RealRoutedEffectiveAddress Root g os ban B) v=>timed r rcat rnext k (rnext o) v
    change projectedInvokes (routedNamedInvokeKey ban)
        (timedBatch f' (.inl c) t (ordered r ((catalog c).map M))).1 =
      projectedInvokes (originalNamedInvokeKey ban) (timedBatch f c t (ordered q (cat c))).1 ∧
      (timedBatch f' (.inl c) t (ordered r ((catalog c).map M))).2=
        (timedBatch f c t (ordered q (cat c))).2
    rw [hCat,←hMap]
    exact hB

end
end JSP960.TrueFourCycle

