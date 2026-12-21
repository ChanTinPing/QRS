module

public import TrueFourCycleNativeLateFixedDeepPrivateBank
public import TrueFourCycleNativeLateMixedBankLayout
public import TrueFourCycleNativeLatePaymentSlots
@[expose] public section

/-! For an actual deep exterior word with no charged named ports,
embed all fixed deep pins and their side cones into one unopened
part of the very same scope tape. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.CompetitionCones
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {A : Type*} {g : Graph} {os : List Offer} {B m : ℕ}

set_option maxHeartbeats 4200000 in
theorem fixed_deep_word_fresh_bank
    (ban : Finset Offer) (e : HostEdge g)
    (p : Address Unit g (trimOffers os ban) B) (l : ℕ)
    (ord : A⊕(↑(deepPrivateSlots l (addressGateWord p).length)) ≃ Fin m) :
    let w := addressGateWord p
    let K := ↑(deepPrivateSlots l w.length)
    let a := canonicalDeepPrivateAddress (B:=B) ban e l w
    let old := oldSlotsOfOrder ord
    let slot := (Equiv.emptySum Empty K).trans (freshPaymentEquiv ord)
    let c := initialFreshRows ban (fun z : Empty×Bool=>z.1.elim) e a
    let row := fun j=>retainedSideCatalog {w} (c j)
    let I := Σ j : (Empty×Bool)⊕K,{u // u∈row j}
    let read := outsideSelectedPrivateCones (Rep:=Bool) ban (latePrivateEntrance e p l)
    (∀ k : K, (callStem (nextCall (a k))).length=k.val.val+1 ∧
      callStem (nextCall (a k))<+:w ∧
      (w.take (l+1))<+:addressGateWord (a k) ∧
      (w.take (l+1))<+:callStem (nextCall (a k)) ∧
      (e,w.take (l+1))∈latePrivateEntrance e p l ∧
      addressGateWord (a k)<+:w) →
    ∃ key : {j : Fin m // j∉old}⊕(Σ i : I,{u // u∈Cone i.2.val})↪{u // u∉read},
      (∀ k : K,(key (.inl (slot (.inr k)))).val=(.inr (e,a k),false)) ∧
      (∀ i (u : {u // u∈Cone i.2.val}),(key (.inr ⟨i,u⟩)).val=
        taggedAttachmentScopeEmbedding ban (u.val,false)) := by
  classical
  intro w K a old slot c row I read hData
  let tag : Empty×Bool→HostEdge g := fun z=>z.1.elim
  let P := {j : Fin m // j∉old}
  let pin : P↪EffectiveScopedBase g os B ban :=
    ⟨fun j=>.inr (e,a ((freshPaymentEquiv ord).symm j)), by
      intro i j hij
      apply (freshPaymentEquiv ord).symm.injective
      let k : K := (freshPaymentEquiv ord).symm i
      let k' : K := (freshPaymentEquiv ord).symm j
      change k=k'
      change ((Sum.inr (e,a k) : EffectiveScopedBase g os B ban)) = Sum.inr (e,a k') at hij
      have hPair : (e,a k)=(e,a k') := Sum.inr.inj hij
      have hPair' := Prod.mk.inj hPair
      have hEq : a k = a k' := hPair'.2
      apply Subtype.ext
      apply Fin.ext
      have hh : (callStem (nextCall (a k))).length=(callStem (nextCall (a k'))).length :=
        congrArg (fun x=>(callStem (nextCall x)).length) hEq
      rw [(hData k).1,(hData k').1] at hh
      exact Nat.add_right_cancel hh⟩
  have hPin (j : P) : pin j=.inr (e,a ((freshPaymentEquiv ord).symm j)) := rfl
  let deep := latePrivateEntrance e p l
  have hR : outsideSelectedNamedAndPrivateCones (Rep:=Bool) ban
      (singletonEntranceScope (os:=os) ban (∅ : Finset (HostEdge g))∪deep) ∅ = read := by
    have he : singletonEntranceScope (os:=os) ban (∅ : Finset (HostEdge g))=∅ := by
      ext i
      rcases i with ⟨j,v⟩
      simp [singletonEntranceScope]
    rw [he,Set.empty_union]
    simp [outsideSelectedNamedAndPrivateCones, namedScopesAsPhysicalReadKeys,read,deep]
  obtain ⟨key,hp,ha⟩ :=
    stopped_full_named_ports_and_deep_private_arm_build_one_unread_bank ban tag
      (fun z=>z.1.elim) e a (fun _=>w)
      (fun k=>by rw [(hData k).1]; omega)
      (by
        intro k j hEq
        change (callStem (nextCall (a k))).length=(callStem (nextCall (a j))).length at hEq
        rw [(hData k).1,(hData j).1] at hEq
        exact Subtype.ext (Fin.ext (Nat.add_right_cancel hEq)))
      (fun k=>(hData k).2.1)
      ∅ (fun z=>z.1.elim) deep
      (fun k=>⟨w.take (l+1),(hData k).2.2.2.2.1,(hData k).2.2.2.1⟩)
      ∅ pin (fun _=>false)
      (by
        intro j f he
        rw [hPin] at he
        cases he)
      (by
        intro j f u hu
        rw [hPin] at hu
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj hu)
        let k := (freshPaymentEquiv ord).symm j
        exact ⟨(hData k).2.2.2.2.2, w.take (l+1),(hData k).2.2.2.2.1,(hData k).2.2.1⟩)
      (fun _ _=>false)
  let lift : {u // u∉outsideSelectedNamedAndPrivateCones (Rep:=Bool) ban
      (singletonEntranceScope (os:=os) ban (∅ : Finset (HostEdge g))∪deep) ∅}↪{u // u∉read} :=
    ⟨fun u=>⟨u.val,hR ▸ u.property⟩,fun _ _ h=>Subtype.ext (congrArg (fun j : {u // u∉read}=>j.val) h)⟩
  refine ⟨key.trans lift,?_,ha⟩
  intro k
  rw [show ((key.trans lift) (.inl (slot (.inr k)))).val=
      (key (.inl (slot (.inr k)))).val from rfl,hp,hPin]
  change ((Sum.inr (e,a ((freshPaymentEquiv ord).symm (freshPaymentEquiv ord k))),false) :
    ScopeKeys g os B ban Bool)=(.inr (e,a k),false)
  rw [Equiv.symm_apply_apply]

end
end JSP960.TrueFourCycle
