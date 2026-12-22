module

public import TrueFourCycleNativeInitialDecodedCodeMass
@[expose] public section

/-! The decoded word length and omitted-count arithmetic do
not depend on the realized clock event. They recover the same
total-mark index used in the host/clock annealed series. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance {R : Type*} {g : Graph} {os : List Offer} {B : ℕ} :
    DecidableEq (Address R g os B) := Classical.decEq _
variable {g : Graph} {os : List Offer} {B L k : ℕ}

theorem bounded_catalogue_words_have_declared_length
    {C O T : Type*} [DecidableEq O] [DecidableEq T]
    (catalogue : C→List O) (next : O→C) (mark : O→T)
    (k : ℕ) (c : C) {word : List T} (h : word∈boundedCatalogueWords catalogue next mark c k) :
    word.length=k := by
  classical
  induction k generalizing c word with
  | zero =>
    obtain rfl := Finset.mem_singleton.mp (show word∈({[]}:Finset (List T)) from h)
    rfl
  | succ k ih =>
    rw [boundedCatalogueWords] at h
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ha
    simp [ih (next a) hw]

theorem decode_private_route_preserves_length
    (e : HostEdge g) (c : Call Unit g os B) (w : List (OfferType os)) :
    (decodePrivateRoute e c w).length=w.length := by
  induction w generalizing c with
  | nil => rfl
  | cons T w ih => simp [decodePrivateRoute,ih]

theorem decoded_initial_private_length_on_its_word
    (ban : Finset Offer) (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (code : EffectiveInitialMarkedCodes g os B ban v vs k)
    (e : ExistingInitialLinkPort g v vs) (word : ↥(existingInitialLinkWords (os:=os) ban B e.val k))
    (h : code.2.2=.inr ⟨e,word⟩) :
    (decodedInitialPrivatePath ban v vs code).length=k := by
  simp only [decodedInitialPrivatePath,h,decode_private_route_preserves_length]
  exact bounded_catalogue_words_have_declared_length catalog nextCall Prod.snd k
    (rootCall (L:=B) () {e.val}) word.property

theorem decoded_paid_mark_count_from_named_private_losses
    (ban : Finset Offer) (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (code : EffectiveInitialMarkedCodes g os B ban v vs k)
    (hK : (decodedInitialPrivatePath ban v vs code).length=k)
    (hN : (Finset.univ \ decodedInitialKept v vs code.2.1).card≤2)
    (hP : (Finset.univ \ decodedInitialPrivateKept ban v vs code).card≤1) :
    Fintype.card (DecodedInitialChartMarks ban v vs code)≤L+k ∧
    L+k-Fintype.card (DecodedInitialChartMarks ban v vs code)≤3 := by
  classical
  let P := decodedInitialPrivateKept ban v vs code
  let N := decodedInitialKept v vs code.2.1
  have hNC : (Finset.univ \ N).card+N.card=L := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    have h := Finset.card_le_univ N
    rw [Fintype.card_fin] at h
    omega
  have hPC : (Finset.univ \ P).card+P.card=k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    have h := Finset.card_le_univ P
    rw [Fintype.card_fin] at h
    omega
  change (Finset.univ \ N).card≤2 at hN
  change (Finset.univ \ P).card≤1 at hP
  rw [show Fintype.card (DecodedInitialChartMarks ban v vs code)=N.card+P.card by
    simp [DecodedInitialChartMarks,DecodedInitialPrivateSlots,DecodedInitialNamedSlots,N,P,Fintype.card_sum]]
  omega

end
end JSP960.TrueFourCycle

