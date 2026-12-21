module

public import TrueFourCycleNativePredictableLogicalScope
@[expose] public section

/-! The fixed predictable address map itself, not merely a
postcomputed matching, identifies exactly the equal raw and replica
keys on the genuine clean prefix. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}

theorem predictableScopedReplayClock_physical
    (seed : Finset Edge) (ban : Finset Offer) (o : Address Root g os B) (rep : Rep) :
    scopedReplayClockPhysical ban (predictableScopedReplayClock seed ban o rep)=(o.2,rep) := by
  classical
  by_cases h : o.2.val∈ban
  · simp [predictableScopedReplayClock,scopedReplayClockPhysical,h]
  · cases e : logicalSeedPort seed ban o <;>
      simp [predictableScopedReplayClock,scopedReplayClockPhysical,h,e,logicalPrivateAddress,thin_trimmedPresentType]

theorem earliestLogicalFace_eq_of_word_and_offer
    (ban : Finset Offer) (o p : Address Root g os B)
    (hw : ordinaryPrivateTail ban o.1.history.back=ordinaryPrivateTail ban p.1.history.back)
    (hT : o.2.val=p.2.val) :
    earliestLogicalFace ban o=earliestLogicalFace ban p := by
  unfold earliestLogicalFace
  rw [hw]
  split <;> simp [hT]

set_option maxHeartbeats 2800000 in
theorem actual_old_equal_raw_keys_have_equal_predictable_keys
    (hinit : ∀ T∈os,Eligible g T)
    {seed : Finset Edge} {seen : Finset ℕ}
    {xs l r : List (Action (Call Root g os B) (Address Root g os B))}
    {roots : Set (Call Root g os B)}
    (h : Chronology (actualPresentation Root g os B hinit) seen xs)
    (hc : Causal nextCall (roots,∅) xs) (hl : l⊆xs) (hr : r⊆xs)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (ban : Finset Offer) (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hClean : extraSnapshot (actualPresentation Root g os B hinit) seed seen xs=∅)
    (r₁ r₂ : Call Root g os B) (h₁ : (physicalCall r₁).focus⊆seed) (h₂ : (physicalCall r₂).focus⊆seed)
    (hw₁ : r₁.history.back=[] ∧ r₁.parent=none) (hw₂ : r₂.history.back=[] ∧ r₂.parent=none)
    (hLocal₁ : Causal nextCall ({r₁},∅) l) (hLocal₂ : Causal nextCall ({r₂},∅) r)
    (hB : 0<B)
    (hDepth₁ : ∀ c o,Action.invoke c o∈l → c.history.back.length<B)
    (hDepth₂ : ∀ c o,Action.invoke c o∈r → c.history.back.length<B)
    {c d : Call Root g os B} {o p : Address Root g os B}
    (ho : Action.read c o∈l) (hp : Action.read d p∈r)
    (a b : Rep) :
    predictableScopedReplayClock seed ban o a=predictableScopedReplayClock seed ban p b ↔
      (o.2,a)=(p.2,b) := by
  classical
  constructor
  · intro hK
    simpa only [predictableScopedReplayClock_physical] using congrArg (scopedReplayClockPhysical ban) hK
  · intro hR
    have hT : o.2=p.2 := congrArg Prod.fst hR
    have hS : a=b := congrArg Prod.snd hR
    have hT' : o.2.val=p.2.val := congrArg Subtype.val hT
    by_cases ho' : o.2.val∈ban
    · have hp' : p.2.val∈ban := hT' ▸ ho'
      simp [predictableScopedReplayClock,ho',hp',hT,hS]
    · have hp' : p.2.val∉ban := hT' ▸ ho'
      obtain ⟨e,hE,_,_,_⟩ := actual_old_offcore_clock_has_predictable_origin hinit h hc hl hCanon hAll
        hRoots ban hBan hClean r₁ h₁ hw₁ hLocal₁ hB hDepth₁ ho ho'
      have hA := actual_clean_raw_identity_gives_one_logical_address hinit h hc hl hr hCanon hAll hRoots
        ban hBan hClean r₁ r₂ h₁ h₂ hw₁.1 hw₂.1 hLocal₁ hLocal₂ hDepth₁ hDepth₂ ho hp ho' hp' hT' e
      have hW : ordinaryPrivateTail ban o.1.history.back=ordinaryPrivateTail ban p.1.history.back :=
        congrArg (fun a : Address Unit g (trimOffers os ban) B=>a.1.history.back) hA
      have hF := earliestLogicalFace_eq_of_word_and_offer ban o p hW hT'
      have hL : logicalSeedPort seed ban o=logicalSeedPort seed ban p := by
        unfold logicalSeedPort
        rw [hF]
      have hE' : logicalSeedPort seed ban p=some e := hL.symm.trans hE
      simp [predictableScopedReplayClock,ho',hp',hE,hE',hS,hA]

end
end JSP960.TrueFourCycle

