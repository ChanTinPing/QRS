module

public import TrueFourCycleNativeSelectorMismatchExtra
public import TrueFourCycleNativeLogicalCoreSplit
public import TrueFourCyclePivotalAncestry
@[expose] public section

/-! Read the marked support from the *actual signed effective
call difference*. Its minimal positive ancestry, not an arbitrary
potential route or a future real prefix, supplies the second read
needed to charge a selector mismatch as an additional defect. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root O C V T : Type*} [LinearOrder V] {g : Graph} {os : List Offer} {B : ℕ}

theorem paired_pivot_path_declared_ancestry
    (P : Presentation O C g os)
    (cat : C→List O) (hCat : ∀ c,cat c⊆P.catalog c)
    (kind : O→T) (target : T) (fuel : ℕ)
    (l r : O→V) (t : V) (c : C) (path : List O)
    (h : PairedPivotPath (cat∘P.next) kind target fuel l r t (cat c) path) :
    ∃ d o ys,kind o=target ∧ ys.length≤2*fuel+1 ∧ CatalogReadAncestry P c d o ys := by
  induction fuel generalizing l r t c path with
  | zero => exact h.elim
  | succ k ih =>
    cases path with
    | nil => exact h.elim
    | cons a path =>
      obtain ⟨ha,_,_,_,_,_,hTail⟩ := h
      rcases hTail with ⟨hHere,_⟩ | ⟨_,_,_,hRest⟩
      · exact ⟨c,a,[.read c a],hHere,by simp,.atRoot (hCat c ha)⟩
      · obtain ⟨d,o,ys,hs,hLen,hAnc⟩ := ih r l (r a) (P.next a) path hRest
        exact ⟨d,o,_,hs,by simp only [List.length_cons]; omega,.child (hCat c ha) hAnc⟩

theorem logical_effective_catalog_subset_raw
    (ban : Finset Offer) (c : Call Root g os B) :
    logicalEffectiveCatalog ban c⊆catalog c := by
  classical
  unfold logicalEffectiveCatalog
  split
  · exact fun _ h=>h
  · exact fun _ h=>List.mem_of_mem_filter h

theorem effective_signed_difference_has_declared_marker_ancestry
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (kind : Address Root g os B→T) (target : T)
    (fuel : ℕ) (l r : Address Root g os B→ℝ)
    (hAgree : ∀ o,kind o≠target → l o=r o)
    (t : ℝ) (c : Call Root g os B)
    (hFlip : (timed l (logicalEffectiveCatalog ban) nextCall fuel c t).2≠
      (timed r (logicalEffectiveCatalog ban) nextCall fuel c t).2) :
    ∃ d o ys,kind o=target ∧ ys.length≤2*fuel+1 ∧ CatalogReadAncestry (actualPresentation Root g os B hinit) c d o ys := by
  let P := actualPresentation Root g os B hinit
  let cat := logicalEffectiveCatalog (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  have hL := congrArg Prod.snd (timed_forget l cat nextCall fuel c t)
  have hR := congrArg Prod.snd (timed_forget r cat nextCall fuel c t)
  change (timed l cat nextCall fuel c t).2≠(timed r cat nextCall fuel c t).2 at hFlip
  rw [hL,hR] at hFlip
  have hShape : ∀ c,cat c⊆P.catalog c := logical_effective_catalog_subset_raw ban
  cases hl : (scannerVisits (cat∘nextCall) l fuel t (cat c)).2 <;>
     cases hr : (scannerVisits (cat∘nextCall) r fuel t (cat c)).2
  · exact (hFlip (hl.trans hr.symm)).elim
  · obtain ⟨p,hp⟩ := paired_pivot_path_of_signed_difference (cat∘nextCall) kind target fuel r l
      (fun o h=>(hAgree o h).symm) t (cat c) hr hl
    exact paired_pivot_path_declared_ancestry P cat hShape kind target fuel r l t c p hp
  · obtain ⟨p,hp⟩ := paired_pivot_path_of_signed_difference (cat∘nextCall) kind target fuel l r
      hAgree t (cat c) hl hr
    exact paired_pivot_path_declared_ancestry P cat hShape kind target fuel l r t c p hp
  · exact (hFlip (hl.trans hr.symm)).elim

abbrev EffectiveScopedBase (g : Graph) (os : List Offer) (B : ℕ) (ban : Finset Offer) :=
  OfferType os ⊕ (HostEdge g×Address Unit g (trimOffers os ban) B)

def logicalMarkerOf (seed : Finset Edge) (ban : Finset Offer) (o : Address Root g os B) :
    EffectiveScopedBase g os B ban :=
  (predictableScopedReplayClock seed ban o ()).1

def rawMarkerOf (ban : Finset Offer) (a : EffectiveScopedBase g os B ban) : OfferType os :=
  (scopedReplayClockPhysical ban (a,())).1

theorem rawMarkerOf_logicalMarkerOf
    (seed : Finset Edge) (ban : Finset Offer) (o : Address Root g os B) :
    rawMarkerOf ban (logicalMarkerOf seed ban o)=o.2 := by
  change (scopedReplayClockPhysical ban (predictableScopedReplayClock seed ban o ())).1=o.2
  rw [predictableScopedReplayClock_physical]

theorem effective_scoped_signed_flip_has_valid_marker
    (hinit : ∀ T∈os,Eligible g T) (seed : Finset Edge) (ban : Finset Offer)
    (target : EffectiveScopedBase g os B ban) (fuel : ℕ)
    (l r : EffectiveScopedBase g os B ban→ℝ)
    (hAgree : ∀ a,a≠target→l a=r a)
    (t : ℝ) (c : Call Root g os B)
    (hFlip : (timed (l∘logicalMarkerOf seed ban) (logicalEffectiveCatalog ban) nextCall fuel c t).2≠
      (timed (r∘logicalMarkerOf seed ban) (logicalEffectiveCatalog ban) nextCall fuel c t).2) :
    ∃ d o ys,logicalMarkerOf seed ban o=target ∧ o.2=rawMarkerOf ban target ∧ ys.length≤2*fuel+1 ∧
      CatalogReadAncestry (actualPresentation Root g os B hinit) c d o ys := by
  obtain ⟨d,o,ys,ho,hLen,hSupport⟩ := effective_signed_difference_has_declared_marker_ancestry hinit
    ban (logicalMarkerOf seed ban) target fuel (l∘logicalMarkerOf seed ban) (r∘logicalMarkerOf seed ban)
    (fun a ha=>hAgree _ ha) t c hFlip
  exact ⟨d,o,ys,ho,by rw [←ho,rawMarkerOf_logicalMarkerOf],hLen,hSupport⟩

end
end JSP960.TrueFourCycle

