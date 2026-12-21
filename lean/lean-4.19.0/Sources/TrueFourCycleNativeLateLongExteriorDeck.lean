module

public import TrueFourCycleNativeLateTetraExteriorDeck
public import TrueFourCycleNativeLateLongFullPlan
@[expose] public section

/-! The fixed dictionary key resolves to at most one physical
pivot per decoded word. Invalid chart rows carry zero mass, and
a capped word inventory is rebuilt deterministically for each
prefix (not estimated by counting all original triangle types). -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {B n b C : ℕ}

def longExteriorCardDeck
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (code : CappedShapeCode n seed.card b 0 1 C) (j : longExteriorAlphabet seed) :
    Option (TetraExteriorChartData g os ban) := do
  let (F,M,X) ← decodeCappedShape seed seen code
  let (e,z,v,l) ← longFixedExteriorData seed ban F M j
  pure ⟨F,M,X,e,z,v,l⟩

def longExteriorSheetWords
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (code : CappedShapeCode n seed.card b 0 1 C) (j : longExteriorAlphabet seed) (s D : ℕ) :
    Finset (List (OfferType (trimOffers os ban))) :=
  match longExteriorCardDeck (g:=g) (os:=os) seed seen ban code j with
  | none => ∅
  | some d => d.wordSheet (B:=B) ban seed s D

theorem long_exterior_sheet_words_card
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (code : CappedShapeCode n seed.card b 0 1 C) (j : longExteriorAlphabet seed) (s D : ℕ) :
    (longExteriorSheetWords (g:=g) (os:=os) (B:=B) seed seen ban code j s D).card≤(3*D)^s := by
  unfold longExteriorSheetWords
  split
  · simp
  · exact tetra_exterior_word_sheet_card ban seed _ s D

def longExteriorDeckMarker
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (code : CappedShapeCode n seed.card b 0 1 C) (j : longExteriorAlphabet seed)
    (word : List (OfferType (trimOffers os ban))) :
    Option (EffectiveScopedBase g os B ban) := do
  let d ← longExteriorCardDeck (g:=g) (os:=os) seed seen ban code j
  exteriorChartMark seed ban d.plane.visibleBirthList.toFinset d.marks d.frontier d.tag word

theorem long_exterior_deck_replays_matching_sheet
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (code : CappedShapeCode n seed.card b 0 1 C) (j : longExteriorAlphabet seed)
    (F : LabelledPlane PhysicalShapeNode) (M X : Finset Edge)
    (e : HostEdge g) (p : Address Unit g (trimOffers os ban) B) (z : Option Edge)
    (v w : List (OfferType (trimOffers os ban))) (l s D : ℕ)
    (hCode : decodeCappedShape seed seen code=some (F,M,X))
    (hData : longFixedExteriorData seed ban F M j=some (e,z,v,l))
    (hW : w∈exteriorChartWordSet (os:=os) (B:=B) seed ban F.visibleBirthList.toFinset M z e s)
    (hCard : (exteriorChartWordSet (os:=os) (B:=B) seed ban F.visibleBirthList.toFinset M z e s).card≤(3*D)^s)
    (hMark : exteriorChartMark seed ban F.visibleBirthList.toFinset M z e w=some (.inr (e,p))) :
    longExteriorCardDeck seed seen ban code j=some (⟨F,M,X,e,z,v,l⟩ : TetraExteriorChartData g os ban) ∧
    w∈longExteriorSheetWords (B:=B) (g:=g) seed seen ban code j s D ∧
    longExteriorDeckMarker seed seen ban code j w=some (.inr (e,p)) := by
  have hD : longExteriorCardDeck seed seen ban code j=
      some (⟨F,M,X,e,z,v,l⟩ : TetraExteriorChartData g os ban) := by
    unfold longExteriorCardDeck
    rw [hCode]
    change (longFixedExteriorData seed ban F M j).bind
      (fun ⟨a,z',v',l'⟩=>some (⟨F,M,X,a,z',v',l'⟩ : TetraExteriorChartData g os ban))=_
    rw [hData]
    rfl
  refine ⟨hD,?_,?_⟩
  · unfold longExteriorSheetWords
    rw [hD]
    simpa [TetraExteriorChartData.wordSheet,hCard] using hW
  · unfold longExteriorDeckMarker
    rw [hD]
    exact hMark

end
end JSP960.TrueFourCycle
