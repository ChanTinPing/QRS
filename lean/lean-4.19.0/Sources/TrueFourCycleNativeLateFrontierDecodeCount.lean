module

public import TrueFourCycleNativeLateFrontierResource
public import TrueFourCycleNativeLateSharedSuffixCount
@[expose] public section

/-! Condition on a decoded stopped shape, not on a completed
physical history. A retained marker and its visible birth rows
fix the earlier private word, and only the suffix still costs
catalogue width. The uninvoked final eager letter need not have
been included in the stopped static support. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance {R : Type*} {g : Graph} {os : List Offer} {B : ℕ} :
    DecidableEq (Address R g os B) := Classical.decEq _
variable {g : Graph} {os : List Offer} {B : ℕ}

def HasDecodedOldWord (seed : Finset Edge) (ban : Finset Offer)
    (rows : Finset (ℕ×Edge)) (marks : Finset Edge) (z : Edge)
    (w : List (OfferType (trimOffers os ban))) : Prop :=
  ∃ (m : ℕ) (L : BirthLog m), L.seed=seed ∧
    retainedPhysicalBirthRows L marks=rows ∧ z∈L.asResourceForest.retain marks ∧
    RegisteredPortWord L ban z w.reverse

theorem decoded_old_word_determined_by_the_one_mark
    (seed : Finset Edge) (ban : Finset Offer) (rows : Finset (ℕ×Edge))
    (marks : Finset Edge) (z : Edge) :
    ∀ a b,HasDecodedOldWord (os:=os) seed ban rows marks z a →
      HasDecodedOldWord seed ban rows marks z b → a=b := by
  rintro a b ⟨m,L,hL,hRows,hRet,hA⟩ ⟨k,K,hK,hRows',_,hB⟩
  have h := retained_registered_old_words_agree_across_charts L K marks marks ban
    (hL.trans hK.symm) (hRows.trans hRows'.symm) z z a.reverse b.reverse hA hB hRet rfl
  simpa only [List.reverse_reverse] using congrArg List.reverse h

def decodedOldWord (seed : Finset Edge) (ban : Finset Offer)
    (rows : Finset (ℕ×Edge)) (marks : Finset Edge) (z : Edge) :
    Option (List (OfferType (trimOffers os ban))) := by
  classical
  exact if h : ∃ w,HasDecodedOldWord seed ban rows marks z w then some (Classical.choose h) else none

theorem actual_retained_mark_decodes_its_old_word
    (seed : Finset Edge) (ban : Finset Offer) (rows : Finset (ℕ×Edge))
    (marks : Finset Edge) (z : Edge) (w : List (OfferType (trimOffers os ban)))
    (h : HasDecodedOldWord seed ban rows marks z w) :
    decodedOldWord seed ban rows marks z=some w := by
  classical
  unfold decodedOldWord
  rw [dite_eq_left (show ∃ w,HasDecodedOldWord seed ban rows marks z w from ⟨w,h⟩)]
  congr 1
  exact decoded_old_word_determined_by_the_one_mark seed ban rows marks z _ _
    (Classical.choose_spec _) h

theorem actual_ordinary_frontier_mark_decodes_from_rows
    (L : BirthLog m) (ban : Finset Offer) (rows : Finset (ℕ×Edge))
    (marks : Finset Edge) (z : Edge) (w : List (OfferType (trimOffers os ban)))
    (hRows : retainedPhysicalBirthRows L marks=rows)
    (hz : z∈marks) (hOrd : z∈L.ordinary)
    (hW : RegisteredPortWord L ban z w.reverse) :
    decodedOldWord L.seed ban rows marks z=some w := by
  classical
  exact actual_retained_mark_decodes_its_old_word _ _ _ _ _ _
    ⟨m,L,rfl,hRows,Finset.mem_filter.mpr ⟨L.ordinaryWithin hOrd,z,hz,.refl⟩,hW⟩

theorem count_fresh_words_after_decoded_old_frontier
    (seed : Finset Edge) (ban : Finset Offer) (rows : Finset (ℕ×Edge))
    (marks : Finset Edge) (z : Edge) (v : List (OfferType (trimOffers os ban)))
    (hw : ∀ T∈(trimOffers os ban).toFinset,Eligible g T) (D : ℕ)
    (hD : ∀ e,((physicalCatalog g (trimOffers os ban).toFinset hw).offers e).card≤D)
    (e : HostEdge g) (hCode : decodedOldWord seed ban rows marks z=some v) (k : ℕ) :
    let c : Call Unit g (trimOffers os ban) B := rootCall () {e}
    let S := ((decodedOldWord seed ban rows marks z).toList.toFinset).biUnion
      (fun u=>boundedCatalogueWords catalog nextCall Prod.snd (privateEndCall c u) k)
    S.card≤(3*D)^k ∧
    ∀ w : List (OfferType (trimOffers os ban)),w.length=k →
      v++w∈boundedCatalogueWords catalog nextCall Prod.snd c (v++w).length → w∈S := by
  classical
  intro c S
  have hc : supportedFocus c := by change ({e}:Finset (HostEdge g)).card≤1; simp
  have hS : S=boundedCatalogueWords catalog nextCall Prod.snd (privateEndCall c v) k := by
    simp [S,hCode]
  rw [hS]
  exact private_catalogue_suffix_uses_only_remaining_width hw D hD c hc v k

end
end JSP960.TrueFourCycle
