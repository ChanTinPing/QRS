module

public import TrueFourCycleNonincidentPhysicalWitness
public import TrueFourCycleNonincidentAmbientTape
public import TrueFourCycleNonincidentAllShapes
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival MeasureTheory Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

/-- Defined only in hosts where the pivot and target are live. The outer
accepted-prefix law itself never conditions on this record existing. -/
structure NativeNonincidentCase (I : Type*) (off : I) (z : Offer) (g : Graph)
    (seed : Finset Edge) (y n : ℕ) where
  os : List Offer
  init : ∀ T∈os,Eligible g T
  m : ℕ
  label : Fin m≃OfferType os
  pivot : Fin m
  tag : (label pivot).val=z
  embed : (OfferType os×Bool)↪I
  offType : embed (label pivot,false)=off
  graphUnique : g.Nodup
  rosterUnique : os.Nodup
  e : HostEdge g
  f : HostEdge g
  partner : f.val∉forwardBadPartner os.toFinset e.val
  fPivot : f.val∈faceEdges (label pivot).val
  canonical : ∀ v∈g.toFinset,v.1<v.2
  labelBound : ∀ v∈g.toFinset,v.2<n
  unseen : y∉faceVerts (label pivot).val
  atTarget : y=e.val.1 ∨ y=e.val.2
  seedLive : seed⊆within (faceVerts (label pivot).val∪{y}) g.toFinset
  noOtherInternal : ∀ T∈os,T≠(label pivot).val → ¬faceVerts T⊆faceVerts (label pivot).val∪{y}

def NativeNonincidentCase.localFree {I : Type*} {off : I} {z : Offer}
    {g : Graph} {seed : Finset Edge} {y n : ℕ}
    (C : NativeNonincidentCase I off z g seed y n) (x : ClockWithout off→ℝ) :
    ClockWithout (C.label C.pivot,false)→ℝ :=
  fun t=>x ⟨C.embed t.val,fun he=>t.property (C.embed.injective (he.trans C.offType.symm))⟩

def NativeNonincidentCase.localTape {I : Type*} {off : I} {z : Offer}
    {g : Graph} {seed : Finset Edge} {y n : ℕ}
    (C : NativeNonincidentCase I off z g seed y n) (x : ClockWithout off→ℝ) :
    OfferType C.os×Bool→ℝ :=
  fillOffClock (C.label C.pivot,false) 1 (C.localFree x)

theorem native_nonincident_case_cover
    {I : Type*} {off : I} {z : Offer} {g : Graph} {seed : Finset Edge} {y n : ℕ}
    (C : NativeNonincidentCase I off z g seed y n)
    (B k : ℕ) (s : ℝ) (hs : s≤2) (x : ClockWithout off→ℝ)
    (hDiff : nativeCutoffDiscrepant C.label C.pivot (C.localTape x) s C.e) :
    ¬nativeTerminalClockGate k (C.localTape x) ∨
    40≤nativeTerminalFourExtra C.init C.label C.pivot B k C.e C.f (C.localTape x) ∨
    ∃ ℓ b,ℓ≤k ∧ b≤80 ∧ b≤ℓ ∧ ∃ c : NonincidentPaidCode n ℓ b 1520,
      let seen := (faceVerts z∪{y}).toList
      let S := nonincidentCanonicalSupport seed z seen c
      C.localTape x∈nonincidentCanonicalFiber C.init C.label C.pivot B k 38 seen c ∧
      S⊆g.toFinset ∧ seed.card+2*(ℓ-b)+1≤S.card ∧ S.card≤seed.card+3*ℓ := by
  by_cases hGate : nativeTerminalClockGate k (C.localTape x)
  · apply Or.inr
    by_cases hOver : 40≤nativeTerminalFourExtra C.init C.label C.pivot B k C.e C.f (C.localTape x)
    · exact Or.inl hOver
    · apply Or.inr
      simpa only [C.tag] using actual_nonincident_cutoff_physical_witness C.init C.graphUnique C.rosterUnique
        C.label C.pivot (C.localTape x) B k n s hs hGate C.e C.f C.partner C.fPivot
        hDiff C.canonical C.labelBound seed y C.unseen C.atTarget C.seedLive
        C.noOtherInternal (lt_of_not_ge hOver)
  · exact Or.inl hGate

end
end JSP960.TrueFourCycle
