module

public import TrueFourCycleNativeLateLongOldFixedPlan
public import TrueFourCycleNativeLateLongExteriorDeck
public import TrueFourCycleNativeLateLongKeyDecoder
@[expose] public section

/-! The actual named and old ordinary rows have a fixed, raw
injective physical key map, even though the ordinary part has
additional occurrence histories. A Boolean replica outside
the pin set is available without adding an ambient candidate. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

theorem actual_mixed_long_fixed_old_pin_embedding
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (hL : 0<L) (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (old : Finset (Fin L)) (Js : List (ScopedStage Root g os B Bool))
    (phaseN : old→Fin Js.length)
    (seed : Finset Edge) (ban assayBan : Finset Offer)
    (hBan : ∀ j,(τ j).val∈ban) (hGone : ∀ j,(τ j).val∈assayBan)
    (rows : Finset (ℕ×Edge)) (M : Finset Edge) (fallback : HostEdge g)
    (phaseP : M→Fin Js.length) :
    let w := fun a=>(decodedOldRosterWord (os:=os) seed ban rows M a).reverse
    let tag (q : M) := decodedOldRosterAttachment (os:=os) seed ban rows M fallback q.val
    let S := retainedInteriorRoster M w tag
    let own := staticInteriorOwner M w tag
    let pn (j : old) : ScopeKeys g os B ban Bool := (.inl (τ j.val),Js[(phaseN j).val].select (τ j.val).val)
    let pin := Sum.elim pn (decodedPaidOldScope seed ban rows M fallback Js phaseP)
    let addr := Sum.elim (fun j : old=>scopedStageClock seed ban Js[(phaseN j).val])
      (fun j : S=>scopedStageClock seed ban Js[(phaseP (own j)).val])
    let pick := Sum.elim (fun j : old=>Js[(phaseN j).val].select)
      (fun j : S=>Js[(phaseP (own j)).val].select)
    (∀ j : S,j.val.val∈assayBan) →
    ∃ key : old⊕S↪RealKeys os Bool,
      (∀ j,scopedReplayClockPhysical ban (pin j)=key j) ∧
      (∀ j,(key j).1.val∈assayBan) ∧ Nonempty (freeIndices key) ∧
      Function.Injective pin ∧
      ∀ j a,scopedReplayClockPhysical ban (addr j a)=(a.2,pick j a.2.val) := by
  classical
  intro w tag S own pn pin addr pick hPriv
  let named (j : old) : RealKeys os Bool := (τ j.val,Js[(phaseN j).val].select (τ j.val).val)
  let priv : S↪RealKeys os Bool := decodedPaidOldPhysicalKeys seed ban rows M fallback Js phaseP
  have hNamed : Function.Injective (Prod.fst∘named) :=
    fun i j h=>Subtype.ext (named_cone_offers_distinct v vs hv τ hτ h)
  have hPrivacy : Function.Injective (Prod.fst∘priv) :=
    decoded_old_pins_are_injective_on_raw_type seed ban rows M fallback Js phaseP
  have hPB (j : S) : (priv j).1.val∉ban :=
    ((mem_trim_iff os ban j.val.val).mp (List.mem_toFinset.mp j.val.property)).2
  let key := namedAndOrdinaryOldPhysicalKeys ban named priv hNamed hPrivacy (fun j=>hBan j.val) hPB
  have hIs (j : old⊕S) : scopedReplayClockPhysical ban (pin j)=key j := by
    cases j with
    | inl j => rfl
    | inr j => exact decoded_old_pins_match_fixed_physical_embedding seed ban rows M fallback Js phaseP j
  have hFree : Nonempty (freeIndices key) := by
    let a : OfferType os := τ ⟨0,hL⟩
    exact ⟨freeBoolReplicaOfAny key
      (combined_old_key_remains_raw_type_injective ban named priv hNamed hPrivacy (fun j=>hBan j.val) hPB) a⟩
  refine ⟨key,hIs,?_,hFree,?_,?_⟩
  · rintro (j|j)
    · exact hGone j.val
    · exact hPriv j
  · intro i j h
    exact key.injective ((hIs i).symm.trans (h ▸ hIs j))
  · rintro (j|j) a
    · exact predictableScopedReplayClock_physical seed ban a _
    · exact predictableScopedReplayClock_physical seed ban a _

theorem static_old_owner_and_position_are_together_injective
    (ban : Finset Offer) (M : Finset Edge) (w : Edge→List (OfferType (trimOffers os ban)))
    (tag : M→HostEdge g) (i j : ↑(retainedInteriorRoster M w tag))
    (hO : staticInteriorOwner M w tag i=staticInteriorOwner M w tag j)
    (hP : staticInteriorPosition M w tag i=staticInteriorPosition M w tag j) :
    i=j := by
  have hi := (static_interior_owner_position M w tag i).2.2
  have hj := (static_interior_owner_position M w tag j).2.2
  rw [hO,hP,hj] at hi
  exact Subtype.ext (Option.some.inj hi).symm

end
end JSP960.TrueFourCycle

