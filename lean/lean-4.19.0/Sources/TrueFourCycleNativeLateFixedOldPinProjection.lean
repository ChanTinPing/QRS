module

public import TrueFourCycleNativeLateFixedOldPaidBank
@[expose] public section

/-! The old pin embedding spends the original physical clock once
per paying raw type. Its complement contains a dummy coordinate
by using the unused replica of any fixed host type; no surplus
hypothesis on the number of eligible types is required. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}

theorem physical_projection_of_decoded_old_pin
    (seed : Finset Edge) (ban : Finset Offer) (rows : Finset (ℕ×Edge)) (M : Finset Edge)
    (fallback : HostEdge g) (Js : List (ScopedStage Root g os B Rep)) (phase : M→Fin Js.length) :
    let w := fun a=>(decodedOldRosterWord (os:=os) seed ban rows M a).reverse
    let tag (q : M) := decodedOldRosterAttachment (os:=os) seed ban rows M fallback q.val
    ∀ T : ↑(retainedInteriorRoster M w tag),
      scopedReplayClockPhysical ban (decodedPaidOldScope seed ban rows M fallback Js phase T)=
        (thinType ban T.val,Js[(phase (staticInteriorOwner M w tag T)).val].select T.val.val) := by
  intro w tag T
  rfl

def decodedPaidOldPhysicalKeys
    (seed : Finset Edge) (ban : Finset Offer) (rows : Finset (ℕ×Edge)) (M : Finset Edge)
    (fallback : HostEdge g) (Js : List (ScopedStage Root g os B Rep))
    (phase : M→Fin Js.length) :
    let w := fun a=>(decodedOldRosterWord (os:=os) seed ban rows M a).reverse
    let tag (q : M) := decodedOldRosterAttachment (os:=os) seed ban rows M fallback q.val
    ↑(retainedInteriorRoster M w tag) ↪ RealKeys os Rep := by
  intro w tag
  refine ⟨fun T=>(thinType ban T.val,Js[(phase (staticInteriorOwner M w tag T)).val].select T.val.val),?_⟩
  intro A C hEq
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun k : RealKeys os Rep=>k.1.val) hEq

theorem decoded_old_pins_match_fixed_physical_embedding
    (seed : Finset Edge) (ban : Finset Offer) (rows : Finset (ℕ×Edge)) (M : Finset Edge)
    (fallback : HostEdge g) (Js : List (ScopedStage Root g os B Rep)) (phase : M→Fin Js.length) :
    let w := fun a=>(decodedOldRosterWord (os:=os) seed ban rows M a).reverse
    let tag (q : M) := decodedOldRosterAttachment (os:=os) seed ban rows M fallback q.val
    ∀ T : ↑(retainedInteriorRoster M w tag),
      scopedReplayClockPhysical ban (decodedPaidOldScope seed ban rows M fallback Js phase T)=
        decodedPaidOldPhysicalKeys seed ban rows M fallback Js phase T := by
  intro w tag T
  rfl

theorem decoded_old_pins_are_injective_on_raw_type
    (seed : Finset Edge) (ban : Finset Offer) (rows : Finset (ℕ×Edge)) (M : Finset Edge)
    (fallback : HostEdge g) (Js : List (ScopedStage Root g os B Rep)) (phase : M→Fin Js.length) :
    Function.Injective (Prod.fst∘decodedPaidOldPhysicalKeys seed ban rows M fallback Js phase) := by
  intro T U h
  apply Subtype.ext
  apply Subtype.ext
  change thinType ban T.val=thinType ban U.val at h
  exact congrArg (fun q : OfferType os=>q.val) h

def freeBoolReplicaOfAny {S A : Type*} [Fintype S] [Fintype A]
    (key : S↪A×Bool) (h : Function.Injective (Prod.fst∘key)) (a : A) :
    freeIndices key := by
  classical
  by_cases ha : ∃ j,(key j).1=a
  · let j := Classical.choose ha
    let q := !(key j).2
    refine ⟨(a,q),?_⟩
    rintro ⟨k,hk⟩
    have hj : (key j).1=a := Classical.choose_spec ha
    have hij : k=j := h ((congrArg Prod.fst hk).trans hj.symm)
    subst k
    have hImpossible : (key j).2=!(key j).2 := congrArg Prod.snd hk
    cases he : (key j).2 <;> simp [he] at hImpossible
  · exact ⟨(a,false),fun ⟨j,hj⟩=>ha ⟨j,congrArg Prod.fst hj⟩⟩

theorem decoded_old_phase_plan_count (M : Finset Edge) (d : ℕ) :
    Fintype.card (↑M→Fin d)=d^M.card := by
  classical
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]

end
end JSP960.TrueFourCycle
