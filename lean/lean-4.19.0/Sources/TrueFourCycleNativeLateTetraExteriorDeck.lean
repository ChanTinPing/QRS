module

public import TrueFourCycleNativeLateTetraExteriorEventCover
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

structure TetraExteriorChartData (g : Graph) (os : List Offer) (ban : Finset Offer) where
  plane : LabelledPlane PhysicalShapeNode
  marks : Finset Edge
  support : Finset Edge
  tag : HostEdge g
  frontier : Option Edge
  oldWord : List (OfferType (trimOffers os ban))
  seam : ℕ

def tetraExteriorCardDeck
    (seed : Finset Edge) (hSix : seed.card=6) (seen : Finset ℕ) (ban : Finset Offer)
    (code : CappedShapeCode n seed.card b 0 1 C) (j : tetraExteriorAlphabet) :
    Option (TetraExteriorChartData g os ban) := do
  let (F,M,X) ← decodeCappedShape seed seen code
  let (e,z,v,l) ← tetraFixedExteriorData seed hSix ban F M j
  pure ⟨F,M,X,e,z,v,l⟩

def TetraExteriorChartData.wordSheet (ban : Finset Offer)
    (seed : Finset Edge) (d : TetraExteriorChartData g os ban) (s D : ℕ) :
    Finset (List (OfferType (trimOffers os ban))) :=
  let S := exteriorChartWordSet (os:=os) (B:=B) seed ban d.plane.visibleBirthList.toFinset d.marks d.frontier d.tag s
  if S.card≤(3*D)^s then S else ∅

theorem tetra_exterior_word_sheet_card (ban : Finset Offer) (seed : Finset Edge)
    (d : TetraExteriorChartData g os ban) (s D : ℕ) : (d.wordSheet (B:=B) ban seed s D).card≤(3*D)^s := by
  classical
  unfold TetraExteriorChartData.wordSheet
  dsimp only
  split
  · assumption
  · simp

def tetraExteriorSheetWords
    (seed : Finset Edge) (hSix : seed.card=6) (seen : Finset ℕ) (ban : Finset Offer)
    (code : CappedShapeCode n seed.card b 0 1 C) (j : tetraExteriorAlphabet) (s D : ℕ) :
    Finset (List (OfferType (trimOffers os ban))) :=
  match tetraExteriorCardDeck (g:=g) (os:=os) seed hSix seen ban code j with
  | none => ∅
  | some d => d.wordSheet (B:=B) ban seed s D

theorem tetra_exterior_sheet_words_card
    (seed : Finset Edge) (hSix : seed.card=6) (seen : Finset ℕ) (ban : Finset Offer)
    (code : CappedShapeCode n seed.card b 0 1 C) (j : tetraExteriorAlphabet) (s D : ℕ) :
    (tetraExteriorSheetWords (g:=g) (os:=os) (B:=B) seed hSix seen ban code j s D).card≤(3*D)^s := by
  unfold tetraExteriorSheetWords
  split
  · simp
  · exact tetra_exterior_word_sheet_card ban seed _ s D

def tetraExteriorDeckMarker
    (seed : Finset Edge) (hSix : seed.card=6) (seen : Finset ℕ) (ban : Finset Offer)
    (code : CappedShapeCode n seed.card b 0 1 C) (j : tetraExteriorAlphabet)
    (word : List (OfferType (trimOffers os ban))) :
    Option (EffectiveScopedBase g os B ban) := do
  let d ← tetraExteriorCardDeck (g:=g) (os:=os) seed hSix seen ban code j
  exteriorChartMark seed ban d.plane.visibleBirthList.toFinset d.marks d.frontier d.tag word

theorem tetra_exterior_deck_replays_matching_sheet
    (seed : Finset Edge) (hSix : seed.card=6) (seen : Finset ℕ) (ban : Finset Offer)
    (code : CappedShapeCode n seed.card b 0 1 C) (j : tetraExteriorAlphabet)
    (F : LabelledPlane PhysicalShapeNode) (M X : Finset Edge)
    (e : HostEdge g) (p : Address Unit g (trimOffers os ban) B) (z : Option Edge)
    (v w : List (OfferType (trimOffers os ban))) (l s D : ℕ)
    (hCode : decodeCappedShape seed seen code=some (F,M,X))
    (hData : tetraFixedExteriorData seed hSix ban F M j=some (e,z,v,l))
    (hW : w∈exteriorChartWordSet (os:=os) (B:=B) seed ban F.visibleBirthList.toFinset M z e s)
    (hCard : (exteriorChartWordSet (os:=os) (B:=B) seed ban F.visibleBirthList.toFinset M z e s).card≤(3*D)^s)
    (hMark : exteriorChartMark seed ban F.visibleBirthList.toFinset M z e w=some (.inr (e,p))) :
    tetraExteriorCardDeck seed hSix seen ban code j=some (⟨F,M,X,e,z,v,l⟩ : TetraExteriorChartData g os ban) ∧
    w∈tetraExteriorSheetWords (B:=B) (g:=g) seed hSix seen ban code j s D ∧
    tetraExteriorDeckMarker seed hSix seen ban code j w=some (.inr (e,p)) := by
  have hD : tetraExteriorCardDeck seed hSix seen ban code j=
      some (⟨F,M,X,e,z,v,l⟩ : TetraExteriorChartData g os ban) := by
    unfold tetraExteriorCardDeck
    rw [hCode]
    change (tetraFixedExteriorData seed hSix ban F M j).bind
      (fun ⟨a,z',v',l'⟩=>some (⟨F,M,X,a,z',v',l'⟩ : TetraExteriorChartData g os ban))=_
    rw [hData]
    rfl
  refine ⟨hD,?_,?_⟩
  · unfold tetraExteriorSheetWords
    rw [hD]
    simpa [TetraExteriorChartData.wordSheet,hCard] using hW
  · unfold tetraExteriorDeckMarker
    rw [hD]
    exact hMark

end
end JSP960.TrueFourCycle
