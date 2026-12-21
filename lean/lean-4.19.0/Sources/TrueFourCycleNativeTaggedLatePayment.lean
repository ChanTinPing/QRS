module

public import TrueFourCycleNativeRetainedUnreadProduct
@[expose] public section

/-! Identify all outside attachments with one tagged address tape.
Distinct attachment labels and distinct logical words survive this
embedding even when their physical triangle type and replica agree.
The late payment applies when each entire assay starts past a fixed
unread entrance, as certified on the decoded stopped cell. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set MeasureTheory AnnotatedProgram
open scoped ENNReal BigOperators List
noncomputable section
variable {g : Graph} {os : List Offer} {B : ℕ}
variable {I P Rep R : Type*} [Fintype I] [DecidableEq I] [Fintype P] [Fintype Rep]
local instance : DecidableEq Offer := Classical.decEq _
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Rep) := Classical.decEq _

def unitAddressOfTagged {J : Type*} (a : Address J g os B) : Address Unit g os B :=
  (⟨(),a.1.history,a.1.focus,a.1.parent⟩,a.2)

theorem unit_address_of_tagged_same_word {J : Type*} (a : Address J g os B) :
    addressGateWord (unitAddressOfTagged a)=word a := rfl

def taggedAttachmentScopeEmbedding (ban : Finset Offer) :
    (Address (HostEdge g) g (trimOffers os ban) B×Rep)↪ScopeKeys g os B ban Rep where
  toFun qr := (Sum.inr (qr.1.1.root,unitAddressOfTagged qr.1),qr.2)
  inj' := by
    rintro ⟨⟨c,T⟩,r⟩ ⟨⟨d,U⟩,s⟩ h
    have hr : r=s := congrArg Prod.snd h
    have hK := Sum.inr.inj (congrArg Prod.fst h)
    have hO : c.root=d.root := congrArg Prod.fst hK
    have hC := congrArg Prod.snd hK
    have hT : T=U := congrArg Prod.snd hC
    have hHist : c.history=d.history := congrArg (fun a=>a.1.history) hC
    have hFocus : c.focus=d.focus := congrArg (fun a=>a.1.focus) hC
    have hParent : c.parent=d.parent := congrArg (fun a=>a.1.parent) hC
    have hcd : c=d := by
      cases c
      cases d
      simp_all only [Call.mk.injEq]
    exact Prod.ext (Prod.ext hcd hT) hr

theorem tagged_attachment_word_subcone_is_unread (ban : Finset Offer)
    (late : Set (HostEdge g×List (OfferType (trimOffers os ban))))
    (a : Address (HostEdge g) g (trimOffers os ban) B) (r : Rep)
    (h : ∃ w,(a.1.root,w)∈late ∧ w<+:word a) :
    taggedAttachmentScopeEmbedding ban (a,r)∉outsideSelectedPrivateCones (Rep:=Rep) ban late := by
  classical
  obtain ⟨w,hw,hP⟩ := h
  intro hm
  have hJ : ∀ w,(a.1.root,w)∈late→¬w<+:addressGateWord (unitAddressOfTagged a) := by
    simpa only [taggedAttachmentScopeEmbedding,Function.Embedding.coeFn_mk,
      outsideSelectedPrivateCones,Finset.mem_filter,Finset.mem_univ,true_and] using hm
  exact hJ w hw (by rwa [unit_address_of_tagged_same_word])

set_option maxHeartbeats 1900000 in
theorem actual_late_tagged_attachment_payment
    (ban : Finset Offer) (late : Set (HostEdge g×List (OfferType (trimOffers os ban))))
    (a : I→Address (HostEdge g) g (trimOffers os ban) B)
    (hDis : Pairwise (fun i j=>Disjoint (Cone (a i)) (Cone (a j))))
    (fuel : I→ℕ) (hCap : ∀ i,(a i).1.history.back.length+fuel i≤B)
    (pin : P↪Address (HostEdge g) g (trimOffers os ban) B)
    (hPin : ∀ p i,pin p∉Cone (a i))
    (default : Rep) (rPin : P→Rep) (rSide : I→Address (HostEdge g) g (trimOffers os ban) B→Rep)
    (slot : I→P) (F : Set (P→ℝ)) (hF : MeasurableSet F)
    (hLatePin : ∀ p,∃ w,((pin p).1.root,w)∈late ∧ w<+:word (pin p))
    (hLateSide : ∀ i,∃ w,((a i).1.root,w)∈late ∧ w<+:word (a i)) :
    let free : ScopeKeys g os B ban Rep→Prop := fun q=>q∉outsideSelectedPrivateCones ban late
    (JSP960.PriorityClockLaw.clockMeasure clockMeasure)
      ((fun y : {q // free q}→ℝ => fun p=>fillUnread free y (taggedAttachmentScopeEmbedding ban p))⁻¹'
        retainedGateEvent a fuel pin rPin rSide slot F) =
    ∫⁻ t in F,∏ i,failMass (a i) (fuel i) (t (slot i))
      ∂(JSP960.PriorityClockLaw.clockMeasure clockMeasure) := by
  classical
  intro free
  apply retained_private_gate_product_on_unread_coordinates a hDis fuel hCap pin hPin default rPin rSide
    slot F hF (taggedAttachmentScopeEmbedding ban) free
  · intro p
    exact tagged_attachment_word_subcone_is_unread ban late _ _ (hLatePin p)
  · intro i q hq
    obtain ⟨w,hw,hW⟩ := hLateSide i
    exact tagged_attachment_word_subcone_is_unread ban late _ _
      ⟨w,hq.1.symm ▸ hw,hW.trans hq.2⟩

set_option maxHeartbeats 2400000 in
/-- A single fixed decoded stopped cell. The old event may use any
measurable history property; its mass multiplies the genuine late
cavity integral, without conditioning on arrival of a future clock. -/
theorem actual_late_payment_in_fixed_stopped_cell [Fintype R]
    (seed : Finset Edge) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call R g os B) Rep))
    (guard : List (Action (Call R g os B) (Address R g os B)) →
      Action (Call R g os B) (Address R g os B)→Bool)
    (late : Set (HostEdge g×List (OfferType (trimOffers os ban))))
    (accept : List (Action (Call R g os B) (Address R g os B))×
      (Unit⊕Action (Call R g os B) (Address R g os B))→Prop)
    (a : I→Address (HostEdge g) g (trimOffers os ban) B)
    (hDis : Pairwise (fun i j=>Disjoint (Cone (a i)) (Cone (a j))))
    (fuel : I→ℕ) (hCap : ∀ i,(a i).1.history.back.length+fuel i≤B)
    (pin : P↪Address (HostEdge g) g (trimOffers os ban) B)
    (hPin : ∀ p i,pin p∉Cone (a i))
    (default : Rep) (rPin : P→Rep) (rSide : I→Address (HostEdge g) g (trimOffers os ban) B→Rep)
    (slot : I→P) (F : Set (P→ℝ)) (hF : MeasurableSet F)
    (hLatePin : ∀ p,∃ w,((pin p).1.root,w)∈late ∧ w<+:word (pin p))
    (hLateSide : ∀ i,∃ w,((a i).1.root,w)∈late ∧ w<+:word (a i)) :
    let G := ((scopedTimedHistory seed ban D Js).stopAtMarkerGuard guard []).readProgram
    let r := outsideSelectedPrivateCones (os:=os) (B:=B) (Rep:=Rep) ban late
    let read := fun q=>q∈r
    let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ScopeKeys g os B ban Rep=>ℝ) read
    let lateE := ((fun y : {q // ¬read q}→ℝ => fun p=>
          fillUnread (fun q=>¬read q) y (taggedAttachmentScopeEmbedding ban p))⁻¹'
          retainedGateEvent a fuel pin rPin rSide slot F)
    (((PriorityClockLaw.clockMeasure clockMeasure).restrict
      (stoppedScopeCell G r (fun z=>accept z.2))).map split) (univ×ˢlateE) =
      (Measure.pi (fun _ : {q : ScopeKeys g os B ban Rep // read q}=>clockMeasure))
        (stoppedScopeLocal G r (fun z=>accept z.2)) *
        ∫⁻ t in F,∏ i,failMass (a i) (fuel i) (t (slot i))
          ∂(PriorityClockLaw.clockMeasure clockMeasure) := by
  classical
  intro G r read split lateE
  rw [deep_private_cone_fixed_cell_product_kernel seed ban D Js guard late accept,Measure.prod_prod,
    Measure.restrict_apply_univ]
  exact congrArg (fun x=> _ * x)
    (actual_late_tagged_attachment_payment ban late a hDis fuel hCap pin hPin default rPin rSide
      slot F hF hLatePin hLateSide)

end
end JSP960.TrueFourCycle

