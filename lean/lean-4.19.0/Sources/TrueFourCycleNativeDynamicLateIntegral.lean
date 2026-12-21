module

public import TrueFourCycleNativeRecordedSuffixChoices
@[expose] public section

/-! Chronological interleavings generally use both old and fresh
pinned marks. The fresh-row lower-dimensional integral is allowed
to use the measured old pins in its integration domain; they are
not frozen as constants before applying the old history law. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set MeasureTheory AnnotatedProgram
open scoped ENNReal BigOperators List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {B : ℕ}
variable {I P Rep R : Type*} [Fintype I] [Fintype P] [Fintype Rep] [Fintype R]
local instance (ban : Finset Offer) :
    DecidableEq (ScopeKeys g os B ban Rep) := Classical.decEq _

set_option maxHeartbeats 3500000 in
theorem actual_fresh_tagged_side_integral_with_old_time_parameters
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
    (slot : I→P)
    (hLatePin : ∀ p,∃ w,((pin p).1.root,w)∈late ∧ w<+:word (pin p))
    (hLateSide : ∀ i,∃ w,((a i).1.root,w)∈late ∧ w<+:word (a i)) :
    let G := ((scopedTimedHistory seed ban D Js).stopAtMarkerGuard guard []).readProgram
    let read := fun q=>q∈outsideSelectedPrivateCones (os:=os) (B:=B) (Rep:=Rep) ban late
    let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ScopeKeys g os B ban Rep=>ℝ) read
    ∀ (F : ({q : ScopeKeys g os B ban Rep // read q}→ℝ)→Set (P→ℝ)),
    (∀ x,MeasurableSet (F x)) →
    let E := {z : ({q : ScopeKeys g os B ban Rep // read q}→ℝ)×
        ({q : ScopeKeys g os B ban Rep // ¬read q}→ℝ) |
      (fun p=>fillUnread (fun q=>¬read q) z.2 (taggedAttachmentScopeEmbedding ban p))∈
        retainedGateEvent a fuel pin rPin rSide slot (F z.1)}
    MeasurableSet E →
    let θ := (Measure.pi (fun _ : {q : ScopeKeys g os B ban Rep // read q}=>clockMeasure)).restrict
      (stoppedScopeLocal G (outsideSelectedPrivateCones ban late) (fun z=>accept z.2))
    (((PriorityClockLaw.clockMeasure clockMeasure).restrict
      (stoppedScopeCell G (outsideSelectedPrivateCones ban late) (fun z=>accept z.2))).map split) E =
        ∫⁻ x, (∫⁻ t in F x,∏ i,failMass (a i) (fuel i) (t (slot i))
          ∂(PriorityClockLaw.clockMeasure clockMeasure)) ∂θ := by
  classical
  intro G read split F hF E hE θ
  rw [deep_private_cone_fixed_cell_product_kernel seed ban D Js guard late accept,
    Measure.prod_apply hE]
  apply lintegral_congr
  intro x
  exact actual_late_tagged_attachment_payment ban late a hDis fuel hCap pin hPin default rPin
    rSide slot (F x) (hF x) hLatePin hLateSide

end
end JSP960.TrueFourCycle

