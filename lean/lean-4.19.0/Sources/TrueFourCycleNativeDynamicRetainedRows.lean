module

public import TrueFourCycleNativeDynamicLateIntegral
public import TrueFourCycleNativeLateRowsFixedCell
public import TrueFourCycleNativeFreshRowCalibration
@[expose] public section

/-! Real tagged retained rows can be integrated over the order
domain whose bounds are the original measured old clocks. This
uses the stopped-cell split first, not an independence claim
after conditioning on the order of the fresh clocks. -/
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
variable {Q P Rep R : Type*} [Fintype Q] [Fintype P] [Fintype Rep] [Fintype R]
local instance (ban : Finset Offer) :
    DecidableEq (Address (HostEdge g) g (trimOffers os ban) B) := Classical.decEq _
local instance (ban : Finset Offer) :
    DecidableEq (ScopeKeys g os B ban Rep) := Classical.decEq _

set_option maxHeartbeats 3200000 in
theorem actual_retained_late_rows_under_measured_old_order
    (seed : Finset Edge) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call R g os B) Rep))
    (guard : List (Action (Call R g os B) (Address R g os B)) →
      Action (Call R g os B) (Address R g os B) → Bool)
    (late : Set (HostEdge g×List (OfferType (trimOffers os ban))))
    (accept : List (Action (Call R g os B) (Address R g os B))×
      (Unit⊕Action (Call R g os B) (Address R g os B))→Prop)
    (c : Q→Call (HostEdge g) g (trimOffers os ban) B)
    (terminal : HostEdge g→Set (List (OfferType (trimOffers os ban))))
    (fuel : Q→ℕ) (hCap : ∀ i,(c i).history.back.length+fuel i≤B)
    (pin : P↪Address (HostEdge g) g (trimOffers os ban) B)
    (hPin : ∀ p,addressGateWord (pin p)∈terminal (pin p).1.root)
    (hTerm : ∀ i,∃ w∈terminal (c i).root,callStem (c i)<+:w)
    (hSame : ∀ i j,i≠j→(c i).root=(c j).root→callStem (c i)=callStem (c j)→
      Disjoint (trueSideChoices (retainedSideCatalog (terminal (c i).root)) (c i))
        (trueSideChoices (retainedSideCatalog (terminal (c j).root)) (c j)))
    (hLatePin : ∀ p,∃ w,((pin p).1.root,w)∈late ∧ w<+:word (pin p))
    (hLateStem : ∀ i,∃ w,((c i).root,w)∈late ∧ w<+:callStem (c i))
    (default : Rep) (rPin : P→Rep) (rSide : Q→Address (HostEdge g) g (trimOffers os ban) B→Rep)
    (slot : Q→P) :
    let G := ((scopedTimedHistory seed ban D Js).stopAtMarkerGuard guard []).readProgram
    let read := fun q=>q∈outsideSelectedPrivateCones (os:=os) (B:=B) (Rep:=Rep) ban late
    let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ScopeKeys g os B ban Rep=>ℝ) read
    let row := fun i=>retainedSideCatalog (terminal (c i).root) (c i)
    let a := fun x : Σ i : Q,{a // a∈row i}=>x.2.val
    ∀ (F : ({q : ScopeKeys g os B ban Rep // read q}→ℝ)→Set (P→ℝ)),
    (∀ x,MeasurableSet (F x)) →
    let E := {z : ({q : ScopeKeys g os B ban Rep // read q}→ℝ)×
        ({q : ScopeKeys g os B ban Rep // ¬read q}→ℝ) |
      (fun p=>fillUnread (fun q=>¬read q) z.2 (taggedAttachmentScopeEmbedding ban p))∈
        retainedGateEvent a (fun i=>fuel i.1) pin rPin (fun i=>rSide i.1) (fun i=>slot i.1) (F z.1)}
    MeasurableSet E →
    let θ := (Measure.pi (fun _ : {q : ScopeKeys g os B ban Rep // read q}=>clockMeasure)).restrict
      (stoppedScopeLocal G (outsideSelectedPrivateCones ban late) (fun z=>accept z.2))
    (((PriorityClockLaw.clockMeasure clockMeasure).restrict
      (stoppedScopeCell G (outsideSelectedPrivateCones ban late) (fun z=>accept z.2))).map split) E =
        ∫⁻ x, (∫⁻ t in F x,∏ i,firstRowPassMass (c i) (row i) (fuel i) (t (slot i))
          ∂(PriorityClockLaw.clockMeasure clockMeasure)) ∂θ := by
  classical
  intro G read split row a F hF E hE θ
  let I := Σ i : Q,{u // u∈row i}
  have hCaller (i : I) : (a i).1=c i.1 :=
    (catalog_mem.mp (retainedSideCatalog_subset _ _ i.2.property)).1
  have hDis := tagged_retained_candidate_cones_disjoint (fun i : I=>i.1) c terminal a
    (fun i=>i.2.property) (by
      intro i j hI hA
      rcases i with ⟨i,x⟩
      rcases j with ⟨j,y⟩
      change i=j at hI
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext hA)) hTerm hSame
  have hC (i : I) : (a i).1.history.back.length+fuel i.1≤B := by rw [hCaller]; exact hCap _
  have hP (p : P) (i : I) : pin p∉Cone (a i) :=
    tagged_retained_candidate_avoids_own_pinned_clock terminal _ _ _ i.2.property (hPin p)
  have hFresh (i : I) : ∃ w,((a i).1.root,w)∈late ∧ w<+:word (a i) := by
    obtain ⟨w,hw,hPre⟩ := hLateStem i.1
    refine ⟨w,by simpa only [hCaller] using hw,hPre.trans ?_⟩
    unfold word callStem
    rw [hCaller]
    exact ⟨[_],rfl⟩
  have hFactor := actual_fresh_tagged_side_integral_with_old_time_parameters seed ban D Js guard late accept
    a hDis (fun i : I=>fuel i.1) hC pin hP default rPin (fun i : I=>rSide i.1) (fun i=>slot i.1)
    hLatePin hFresh F hF hE
  refine hFactor.trans (lintegral_congr ?_)
  intro x
  apply lintegral_congr
  intro t
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro i _
  rw [first_row_pass_mass_exact (c i) (row i) (retainedSideCatalog_subset _ _) (fuel i) (hCap i)]
  exact (Finset.prod_subtype (row i).toFinset (fun _=>List.mem_toFinset)
    (fun o=>failMass o (fuel i) (t (slot i)))).symm

end
end JSP960.TrueFourCycle


