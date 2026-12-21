module

public import TrueFourCycleNativeInitialNamedSeamDecode
@[expose] public section

/-! The full all-fresh clock geometry is a deterministic
function of a finite effective code. The measured event below
does not select clocks, sites, or terminal words after seeing
a positive continuation. Proof objects used to certify a code
have no influence on these decoded coordinates. -/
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
variable {g : Graph} {os : List Offer} {B L k d : ℕ}

section
variable (ban : Finset Offer) (v : ℕ) (vs : Fin (L+1)↪ℕ) (τ : Fin L→OfferType os)
local notation "Code" => EffectiveInitialMarkedCodes g os B ban v vs k
local notation "KAddr" => Address Unit g (trimOffers os ban) B
local notation "Addr" => Address (HostEdge g) g (trimOffers os ban) B

def decodedInitialPrivatePath (code : Code) : List (PrivateMember g (trimOffers os ban) B) :=
  match code.2.2 with
  | .inl _ => []
  | .inr z => decodePrivateRoute z.1.val (rootCall (L:=B) () {z.1.val}) z.2.val

def decodedInitialPrivateKept (code : Code) :
    Finset (Fin (decodedInitialPrivatePath ban v vs code).length) :=
  Finset.univ.filter (fun j=>some (decodedInitialPrivatePath ban v vs code)[j]≠
    (decodedInitialPrivatePath ban v vs code).getLast?)

abbrev DecodedInitialNamedSlots (code : Code) :=
  ↥(decodedInitialKept v vs code.2.1)
abbrev DecodedInitialPrivateSlots (code : Code) :=
  ↥(decodedInitialPrivateKept ban v vs code)
abbrev DecodedInitialChartMarks (code : Code) :=
  DecodedInitialNamedSlots ban v vs code ⊕ DecodedInitialPrivateSlots ban v vs code
abbrev DecodedInitialChartRows (code : Code) :=
  (DecodedInitialNamedSlots ban v vs code×Bool) ⊕ DecodedInitialPrivateSlots ban v vs code

def decodedInitialMarkKey (code : Code) :
    DecodedInitialChartMarks ban v vs code→EffectiveScopedBase g os B ban :=
  Sum.elim (fun j=>.inl (τ j.val))
    (fun j=>.inr ((decodedInitialPrivatePath ban v vs code)[j.val]))

def decodedInitialMarkDirection (code : Code) :
    DecodedInitialChartMarks ban v vs code→Bool⊕Unit :=
  initialPaidChartColor (decodedInitialDirection v vs code.2.1)

def decodedInitialMarkRank (code : Code) :
    DecodedInitialChartMarks ban v vs code→ℕ :=
  initialPaidChartRank (L+B)
    (fun j : DecodedInitialNamedSlots ban v vs code=>routedNamedRank
      (decodedInitialDirection v vs code.2.1 j) j.val)
    (fun j : DecodedInitialPrivateSlots ban v vs code=>
      (callStem (decodedInitialPrivatePath ban v vs code)[j.val].2.1).length)

def decodedInitialTerminal (code : Code) : HostEdge g→List (OfferType (trimOffers os ban)) :=
  match (decodedInitialPrivatePath ban v vs code).getLast? with
  | none => fun _=>[]
  | some z => solePrivateTerminal ban z.1 z.2

def decodedInitialRow (code : Code) :
    DecodedInitialChartRows ban v vs code→Call (HostEdge g) g (trimOffers os ban) B :=
  Sum.elim
    (fun j=>let e := decodedInitialTags v vs code.2.1 j; rootCall e {e})
    (fun j=>let z := (decodedInitialPrivatePath ban v vs code)[j.val]; attachCallTag z.1 (nextCall z.2))

def decodedInitialSrc (code : Code) :
    DecodedInitialChartRows ban v vs code→DecodedInitialChartMarks ban v vs code :=
  Sum.elim (fun j=>.inl j.1) Sum.inr

def decodedInitialLane (code : Code) : DecodedInitialChartMarks ban v vs code→Bool :=
  Sum.elim (decodedInitialDirection v vs code.2.1) (fun _=>true)

def decodedInitialSelector (code : Code) (num : EffectiveScopedBase g os B ban≃Fin d)
    (target : Fin d) (b : Bool) : EffectiveScopedBase g os B ban→Bool :=
  if b then scopedFullSelector num target code.1.1
  else scopedPrefixSelector num (if code.1.2 then target.val else target.val+1)

def decodedInitialPaidEvent (code : Code) (num : EffectiveScopedBase g os B ban≃Fin d)
    (target : Fin d) (q : ℕ) : Set (ScopeKeys g os B ban Bool→ℝ) :=
  let pin := decodedInitialMarkKey ban v vs τ code
  let row := decodedInitialRow ban v vs code
  let ter := decodedInitialTerminal ban v vs code
  let color := decodedInitialMarkDirection ban v vs code
  let rank := decodedInitialMarkRank ban v vs code
  let src := decodedInitialSrc ban v vs code
  let r (j : DecodedInitialChartMarks ban v vs code) := decodedInitialSelector ban v vs code num target
      (decodedInitialLane ban v vs code j)
  let mark (x : ScopeKeys g os B ban Bool→ℝ) (j : DecodedInitialChartMarks ban v vs code) :=
    x (pin j,r j (pin j))
  let bank (x : ScopeKeys g os B ban Bool→ℝ) (j : DecodedInitialChartRows ban v vs code) (a : Addr) :=
    x (taggedAttachmentScopeEmbedding ban (a,r (src j) (.inr (a.1.root,unitAddressOfTagged a))))
  {x | Function.Injective (mark x) ∧ (∀ j,mark x j∈Icc (0:ℝ) 1) ∧
    (∀ i j,color i=color j → mark x i<mark x j → rank i<rank j) ∧
    ∀ j,privateRowPass (retainedSideCatalog {ter (row j).root} (row j)) q (mark x (src j)) (bank x j)}

end

end
end JSP960.TrueFourCycle

