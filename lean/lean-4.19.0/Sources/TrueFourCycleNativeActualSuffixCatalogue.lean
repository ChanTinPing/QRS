module

public import TrueFourCycleNativeActualMixedWordCut
public import TrueFourCycleAbstractSuffixChoices
@[expose] public section

/-! The late choices supplied to the abstract suffix enumerator are
the real effective child rows, evaluated at the caller reconstructed
from the already enumerated logical word. Preplanted named factors
are forced slots and do not incur the row degree. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

noncomputable local instance : DecidableEq (OfferType os) := Classical.decEq _

def backwardReplayCaller (start : Call Root g os B) : List (OfferType os)→Call Root g os B
  | [] => start
  | a::tail => nextCall (backwardReplayCaller start tail,a)

def actualSuffixChildRow (ban : Finset Offer) (root : Call Root g os B)
    (back : List (OfferType os)) : Finset (OfferType os) := by
  classical
  let c := backwardReplayCaller root back
  exact if ActualCorePort os.toFinset c then
    ((logicalEffectiveCatalog ban c).map Prod.snd).toFinset else ∅

theorem actual_catalog_row_type_card_le
    (hinit : ∀ T∈os,Eligible g T) (maxY : ℕ)
    (hCodeg : ∀ e∈g.toFinset,(incidence os.toFinset e).card≤maxY)
    (c : Call Root g os B) (hc : ActualCorePort os.toFinset c)
    (cat : List (Address Root g os B)) (hCat : cat⊆catalog c) :
    ((cat.map Prod.snd).toFinset).card≤2*maxY := by
  classical
  let K : Finset (OfferType os) := (cat.map Prod.snd).toFinset
  let types : OfferType os ↪ Offer := ⟨Subtype.val,Subtype.val_injective⟩
  let P := actualPresentation Root g os B hinit
  have hC : K.map types⊆(physicalCall c).focus.biUnion (incidence os.toFinset) := by
    intro t ht
    obtain ⟨T,hT,rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨o,ho,hEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hT)
    subst T
    obtain ⟨e,he,hFace⟩ := (catalog_mem.mp (hCat ho)).2.2
    exact Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_filter.mpr ⟨o.2.property,mem_faceEdges.mpr hFace⟩⟩
  have hSize : (physicalCall c).focus.card≤2 := by
    rcases hc with ⟨e,hE,_⟩|⟨e,f,_,_,_,_,_,hE,_⟩
    · simp [hE]
    · rw [hE]
      exact (Finset.card_insert_le _ _).trans (by simp)
  calc
    K.card = (K.map types).card := (Finset.card_map _).symm
    _ ≤ ((physicalCall c).focus.biUnion (incidence os.toFinset)).card := Finset.card_le_card hC
    _ ≤ ∑ e∈(physicalCall c).focus,(incidence os.toFinset e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e∈(physicalCall c).focus,maxY := Finset.sum_le_sum fun e he=>
      hCodeg e (List.mem_toFinset.mpr (P.focusInHost c e he))
    _ = (physicalCall c).focus.card*maxY := by simp
    _ ≤ 2*maxY := Nat.mul_le_mul_right _ hSize

theorem actual_suffix_child_row_card_le
    (hinit : ∀ T∈os,Eligible g T) (maxY : ℕ)
    (hCodeg : ∀ e∈g.toFinset,(incidence os.toFinset e).card≤maxY)
    (ban : Finset Offer) (root : Call Root g os B) (back : List (OfferType os)) :
    (actualSuffixChildRow ban root back).card≤2*maxY := by
  classical
  unfold actualSuffixChildRow
  dsimp only
  split
  · exact actual_catalog_row_type_card_le hinit maxY hCodeg _ (by assumption) _
      (logical_effective_catalog_subset_raw _ _)
  · simp

def namedEffectiveSlot (ban : Finset Offer) (T : OfferType os) : Option (OfferType os) := by
  classical exact if T.val∈ban then some T else none

set_option maxHeartbeats 2400000 in
theorem paired_effective_path_in_actual_suffix_roster
    {T : Type*} (hinit : ∀ t∈os,Eligible g t) (ban : Finset Offer)
    (kind : Address Root g os B→T) (pivot : T)
    (depth : ℕ) (l r : Address Root g os B→ℝ) (t : ℝ)
    (root : Call Root g os B) (back : List (OfferType os))
    (hRoot : ActualCorePort os.toFinset (backwardReplayCaller root back))
    (path : List (Address Root g os B))
    (h : PairedPivotPath (logicalEffectiveCatalog ban∘nextCall) kind pivot depth l r t
      (logicalEffectiveCatalog ban (backwardReplayCaller root back)) path) :
    let w := path.map Prod.snd
    w∈suffixWords (actualSuffixChildRow ban root) back (w.map (namedEffectiveSlot ban)) := by
  classical
  induction depth generalizing l r t back path with
  | zero => exact h.elim
  | succ n ih =>
    cases path with
    | nil => exact h.elim
    | cons a tail =>
      obtain ⟨ha,_,_,_,_,_,hT⟩ := h
      have hRaw := logical_effective_catalog_subset_raw ban _ ha
      have hAt := (catalog_mem.mp hRaw).1
      have hChoice : a.2∈lateCandidateSet (actualSuffixChildRow ban root) back (namedEffectiveSlot ban a.2) := by
        by_cases hP : a.2.val∈ban
        · simp [namedEffectiveSlot,hP,lateCandidateSet]
        · simpa [namedEffectiveSlot,hP,lateCandidateSet,actualSuffixChildRow,hRoot,ha] using
            (List.mem_map.mpr ⟨a,ha,rfl⟩ : a.2∈(logicalEffectiveCatalog ban
              (backwardReplayCaller root back)).map Prod.snd)
      have hNext : backwardReplayCaller root (a.2::back)=nextCall a := by
        rw [backwardReplayCaller,←hAt,Prod.eta]
      have hNextPort : ActualCorePort os.toFinset (backwardReplayCaller root (a.2::back)) := by
        rw [hNext]
        exact actual_core_port_closed_by_named_child hinit os.toFinset _ hRoot a hRaw a.2.property
      change (a.2::tail.map Prod.snd) ∈ suffixWords (actualSuffixChildRow ban root) back
        (namedEffectiveSlot ban a.2 :: (tail.map Prod.snd).map (namedEffectiveSlot ban))
      rw [mem_suffixWords_iff]
      refine ⟨hChoice,?_⟩
      rcases hT with ⟨_,rfl⟩ | ⟨_,_,_,hTail⟩
      · trivial
      · exact (mem_suffixWords_iff _ _ _ _).mp
          (ih r l (r a) (a.2::back) hNextPort tail (hNext.symm ▸ hTail))

end
end JSP960.TrueFourCycle

