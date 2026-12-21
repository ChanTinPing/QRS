module

public import TrueFourCycleRestoreNativeCompleteWord
public import BookJointSurvivalEarlierBlock
public import BookJointSurvivalRawSupportBound
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.PhysicalInvocation JSP960.BookJointSurvival.ChronologicalScan
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open scoped Classical
noncomputable section

theorem restore_full_word_contains_cut {O C : Type*}
    (get : O→ℝ) (cat : C→List O) (next : O→C) (k : ℕ)
    (cs : List C) (r : C) (hr : r∈cs) (s t : ℝ) (hst : s≤t) :
    (timed get cat next k r s).1⊆restoreCompleteWord get cat next k t cs := by
  have hPrefix := (timed_lower_prefix get cat next k r s t hst).subset
  intro a ha
  have ha' := hPrefix ha
  induction cs with
  | nil => simp at hr
  | cons c rs ih =>
    apply List.mem_append.mpr
    rcases List.mem_cons.mp hr with rfl|hr'
    · exact Or.inl ha'
    · exact Or.inr (ih hr')

theorem restore_untouched_of_absent {V : Type*} [LinearOrder V] (g : Graph)
    (L : List Offer) (prio : Offer→V) (e : Edge) (t : V) (he : e∉g) :
    ¬untouched g L prio e t := fun h=>he (mem_of_mem_scan _ _ h)

set_option maxHeartbeats 750000 in
/-- The actual full-exterior readout applies at the two internal clocks and
    at 1, all under the *same* zero induced excess test. An absent resource
    is deterministically dead, and never uses a private bank. -/
theorem restore_actual_all_cut_leaves {n J B : ℕ} (a b c d : Fin n)
    (g : Graph) (hg : g.Nodup) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (L : List Offer) (prio : Offer→ℝ)
    (hs : L.Pairwise (fun S T=>prio S<prio T))
    (es : Fin J ↪ HostEdge g) (k : ℕ) (hk : k≤B)
    (hEdges : ∀ e : HostEdge g,e.val∈restoreRimSeed g a b c d ↔ ∃ i,es i=e) :
    let off := nativeRimInternal a b c d
    ∀ hi : ∀ T∈restoreExterior off L,Eligible g T,
      let P := actualPresentation (Fin J) g (restoreExterior off L) B hi
      let cs := restoreRootSlots (os:=restoreExterior off L) es B
      let get := prio ∘ P.kind
      let w := restoreCompleteWord get P.catalog P.next k 1 cs
      extraSnapshot P (restoreRimSeed g a b c d) (restoreRimVertices a b c d) w=∅ →
      (¬rawOfferWalkWithin (restoreExterior off L).toFinset prio k) →
      ∀ e : Edge, coversFocus (restoreRimVertices a b c d) {e} → ∀ t≤(1:ℝ),
        untouched g L prio e t ↔
          restoreForceSafe off g L prio {e} t ∧ untouched g (restoreExterior off L) prio e t := by
  intro off hi P cs get w hZero hCap e hFocus t ht
  by_cases he : e∈g
  · have hSeed : e ∈ restoreRimSeed g a b c d := by
      change e ∈ JSP960.BookJointSurvival.within (restoreRimVertices a b c d) g.toFinset
      unfold JSP960.BookJointSurvival.within
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he,hFocus e (mem_singleton_self e)⟩
    obtain ⟨i,hOwner⟩ := (hEdges ⟨e,List.mem_toFinset.mpr he⟩).mp hSeed
    let r := restoreRoot (os:=restoreExterior off L) es B i
    have hR (q : Call (Fin J) g (restoreExterior off L) B) (hq : q∈cs) :
        coversFocus (restoreRimVertices a b c d) (P.data q).focus := by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
      change coversFocus _ (physicalCall (restoreRoot es B j)).focus
      rw [restore_rim_root_focus]
      intro f hf
      obtain rfl := Finset.mem_singleton.mp hf
      have h := (hEdges (es j)).mpr ⟨j,rfl⟩
      unfold restoreRimSeed JSP960.BookJointSurvival.within at h
      exact (Finset.mem_filter.mp h).2
    have hDis (q : Call (Fin J) g (restoreExterior off L) B) (hq : q∈cs)
        (z : Call (Fin J) g (restoreExterior off L) B) (hz : z∈cs) (hne : q≠z) :
        Disjoint (P.data q).focus (P.data z).focus := by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
      change Disjoint (physicalCall (restoreRoot es B i)).focus (physicalCall (restoreRoot es B j)).focus
      rw [restore_rim_root_focus,restore_rim_root_focus]
      apply Finset.disjoint_left.mpr
      intro f hfi hfj
      have heq := (Finset.mem_singleton.mp hfi).symm.trans (Finset.mem_singleton.mp hfj)
      exact hne (congrArg (restoreRoot (os:=restoreExterior off L) es B) (es.injective (Subtype.ext heq)))
    have hDistinct : (cs.map Call.root).Nodup := by
      unfold cs restoreRootSlots
      rw [List.map_ofFn]
      exact List.nodup_ofFn.mpr (fun _ _ h=>h)
    have hD (c : Call (Fin J) g (restoreExterior off L) B) (hc : c∈cs) :
        k+c.history.back.length≤B+1 := by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
      change k+0≤B+1
      omega
    have hNo' : ¬RawReach get P.catalog P.next k r t := genuine_rawReach_excluded_by_offer_cap P prio k r t hCap
    have hRoot : (P.data r).focus={e} := by
      change (physicalCall (restoreRoot es B i)).focus={e}
      rw [restore_rim_root_focus,hOwner]
    have hLeaf := restore_native_zero_extra_leaf a b c d g hg hCanon L P
      (fun T hT f hf=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hi T hT)) f (mem_faceEdges.mp hf)))
      prio hs w {q | q∈cs} (restore_completeWord_chronology P get k 1 cs _ hR)
      (restore_completeWord_causal get P.catalog P.next k 1 cs ({q | q∈cs},∅) (fun _ h=>h))
      (by
        intro q o p ho hp heq
        have hA := (catalog_mem.mp ho).1.trans (catalog_mem.mp hp).1.symm
        exact Prod.ext hA (Subtype.ext heq))
      hR hDis hZero (restore_completeWord_nodup get k 1 cs hDistinct hD)
      k r t (restore_full_word_contains_cut get P.catalog P.next k cs r (List.mem_ofFn.mpr ⟨i,rfl⟩) t 1 ht) hNo'
      (by rw [show (P.data r).parent=none from rfl]; simp)
    rw [hRoot] at hLeaf
    simpa [ChronologicalScan.focusAlive] using hLeaf
  · exact ⟨fun h=>(restore_untouched_of_absent g L prio e t he h).elim,
      fun h=>(restore_untouched_of_absent g (restoreExterior off L) prio e t he h.2).elim⟩

end
end JSP960.TrueFourCycle
