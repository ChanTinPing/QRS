module

public import TrueFourCycleNativeFreshRowEnvelope
public import TrueFourCycleNativeFixedWordPreplant
@[expose] public section

/-! Actual old/fresh fixed-code time payment. Fresh retained
competitors are priced on the exact unread cones, not on a
restarted physical graph after the diagnostic. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set MeasureTheory AnnotatedProgram
open scoped ENNReal BigOperators List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {B : ℕ}
variable {Rep R : Type*} [Fintype Rep] [Fintype R]
local instance (ban : Finset Offer) :
    DecidableEq (Address (HostEdge g) g (trimOffers os ban) B) := Classical.decEq _
local instance (ban : Finset Offer) :
    DecidableEq (ScopeKeys g os B ban Rep) := Classical.decEq _

set_option maxHeartbeats 3200000 in
theorem actual_stopped_mixed_paid_rows_time_factorial
    {m : ℕ} (old new : Finset (Fin m)) (hDis : Disjoint old new)
    (κ : ℝ) (hκ : 0<κ) (β₀ B₁ : ℝ≥0∞)
    (seed : Finset Edge) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call R g os B) Rep))
    (guard : List (Action (Call R g os B) (Address R g os B)) →
      Action (Call R g os B) (Address R g os B) → Bool)
    (late : Set (HostEdge g×List (OfferType (trimOffers os ban))))
    (accept : List (Action (Call R g os B) (Address R g os B))×
      (Unit⊕Action (Call R g os B) (Address R g os B))→Prop)
    (c : {j : Fin m // j∈new}→Call (HostEdge g) g (trimOffers os ban) B)
    (terminal : HostEdge g→Set (List (OfferType (trimOffers os ban))))
    (fuel : {j : Fin m // j∈new}→ℕ) (hCap : ∀ i,(c i).history.back.length+fuel i≤B)
    (pin : {j : Fin m // j∉old}↪Address (HostEdge g) g (trimOffers os ban) B)
    (hPin : ∀ p,addressGateWord (pin p)∈terminal (pin p).1.root)
    (hTerm : ∀ i,∃ w∈terminal (c i).root,callStem (c i)<+:w)
    (hSame : ∀ i j,i≠j→(c i).root=(c j).root→callStem (c i)=callStem (c j)→
      Disjoint (trueSideChoices (retainedSideCatalog (terminal (c i).root)) (c i))
        (trueSideChoices (retainedSideCatalog (terminal (c j).root)) (c j)))
    (hLatePin : ∀ p,∃ w,((pin p).1.root,w)∈late ∧ w<+:word (pin p))
    (hLateStem : ∀ i,∃ w,((c i).root,w)∈late ∧ w<+:callStem (c i))
    (default : Rep) (rPin : {j : Fin m // j∉old}→Rep) (rSide : {j : Fin m // j∈new}→Address (HostEdge g) g (trimOffers os ban) B→Rep)
    (hw : ∀ T∈(trimOffers os ban).toFinset,Eligible g T)
    (hPair : ∀ i, ∃ e f : CutEdge g,∃ p : OfferType (trimOffers os ban),
      e≠f ∧ (c i).focus={e,f} ∧ (c i).parent=some p ∧ e.val∈faceEdges p.val ∧ f.val∈faceEdges p.val)
    (K : Type*) [Fintype K]
    (W : ∀ _i : {j : Fin m // j∈new},K→List (OfferType (trimOffers os ban)))
    (hTerminal : ∀ i,terminal (c i).root=range (W i))
    (hBig : 1024≤κ)
    (hCal : let C := physicalCatalog g (trimOffers os ban).toFinset hw
      ∀ i,∀ n∈({fuel i,fuel i+1}:Finset ℕ),∀ e p,p∈C.offers e→∀ t∈Icc (0:ℝ) 1,
        C.omit (C.depthHit n) e p t≤2*benchmark κ t)
    (hBudget : (ENNReal.ofReal (4*2^(Fintype.card K)))^new.card≤ B₁) :
    let Q := {j : Fin m // j∈new}
    let O := {j : Fin m // j∈old}
    let P := {j : Fin m // j∉old}
    let slot (j : Q) : P := ⟨j.val,fun ho=>Finset.disjoint_left.mp hDis ho j.property⟩
    let S := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m=>ℝ) (fun j=>j∈old)
    let G := ((scopedTimedHistory seed ban D Js).stopAtMarkerGuard guard []).readProgram
    let read := fun q=>q∈outsideSelectedPrivateCones (os:=os) (B:=B) (Rep:=Rep) ban late
    let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ScopeKeys g os B ban Rep=>ℝ) read
    let row := fun i=>retainedSideCatalog (terminal (c i).root) (c i)
    let a := fun x : Σ i : Q,{a // a∈row i}=>x.2.val
    let θ := (Measure.pi (fun _ : {q : ScopeKeys g os B ban Rep // read q}=>clockMeasure)).restrict
      (stoppedScopeLocal G (outsideSelectedPrivateCones ban late) (fun z=>accept z.2))
    ∀ (oldPin : ({q : ScopeKeys g os B ban Rep // read q}→ℝ)→(O→ℝ)),
    Measurable oldPin →
    Measure.map oldPin θ≤(Measure.pi (fun _ : O=>clockMeasure)).withDensity
      (fun u=>β₀*∏ j : O,weightENN κ (u j)) →
    let A := {z : (O→ℝ)×(P→ℝ) | StrictMono (S.symm z) ∧
      ∀ j,S.symm z j∈Icc (0:ℝ) 1}
    let F := fun x=>Prod.mk (oldPin x) ⁻¹' A
    let E := {z : ({q : ScopeKeys g os B ban Rep // read q}→ℝ)×
        ({q : ScopeKeys g os B ban Rep // ¬read q}→ℝ) |
      (fun p=>fillUnread (fun q=>¬read q) z.2 (taggedAttachmentScopeEmbedding ban p))∈
        retainedGateEvent a (fun i=>fuel i.1) pin rPin (fun i=>rSide i.1) (fun i=>slot i.1) (F z.1)}
    MeasurableSet E →
    (((PriorityClockLaw.clockMeasure clockMeasure).restrict
      (stoppedScopeCell G (outsideSelectedPrivateCones ban late) (fun z=>accept z.2))).map split) E ≤
      (β₀*B₁*(ENNReal.ofReal (1+2*κ))^((Finset.univ \ (old∪new)).card)) *
        ((ENNReal.ofReal (paidWindowMass κ 1))^m * (m.factorial : ℝ≥0∞)⁻¹) := by
  classical
  intro Q O P slot S G read split row a θ oldPin hm hOld A F E hE
  have hA : MeasurableSet A := by
    have hs : MeasurableSet {x : Fin m→ℝ | StrictMono x} := by
      simp only [StrictMono,ofPred_forall]
      apply MeasurableSet.iInter
      intro i
      apply MeasurableSet.iInter
      intro j
      by_cases h : i < j
      · simpa [h] using measurableSet_lt
          (measurable_pi_apply i : Measurable (fun x : Fin m→ℝ=>x i)) (measurable_pi_apply j)
      · simp [h]
    have hBox : MeasurableSet {x : Fin m→ℝ | ∀ j,x j∈Icc (0:ℝ) 1} := by
      rw [ofPred_forall]
      exact MeasurableSet.iInter (fun j=>measurable_pi_apply j measurableSet_Icc)
    exact S.symm.measurable (hs.inter hBox)
  have hF (x) : MeasurableSet (F x) := (measurable_const.prodMk measurable_id) hA
  have hFactor := actual_retained_late_rows_under_measured_old_order seed ban D Js guard late accept
    c terminal fuel hCap pin hPin hTerm hSame hLatePin hLateStem default rPin rSide slot F hF hE
  rw [hFactor]
  apply mixed_measured_pin_simplex_payment θ old new hDis κ hκ β₀ B₁ _ oldPin hm hOld
  intro x
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=Measure.pi (fun _ : P=>clockMeasure)) (hF x)] with t ht
  have hBox : ∀ j,S.symm (oldPin x,t) j∈Icc (0:ℝ) 1 := ht.2
  have hT (j : P) : t j∈Icc (0:ℝ) 1 := by
    have h := hBox j.val
    change (if hj : j.val∈old then oldPin x ⟨j.val,hj⟩ else t ⟨j.val,hj⟩)∈Icc (0:ℝ) 1 at h
    simpa only [dite_eq_right j.property] using h
  let b := ENNReal.ofReal (4*2^(Fintype.card K))
  have hProd : ∀ j : Q,firstRowPassMass (c j) (row j) (fuel j) (t (slot j))
      ≤ b*weightENN κ (t (slot j)) := by
    intro j
    obtain ⟨e,f,p,hN,hF,hP,he,hf⟩ := hPair j
    unfold row
    rw [hTerminal j]
    exact actual_fresh_paired_row_uniform_envelope hw (c j) e f p hN hF hP he hf
      (fuel j) (hCap j) (W j) _ κ 2 hBig (by norm_num) le_rfl (hT (slot j)) (hCal j)
  refine (Finset.prod_le_prod (fun j _=>hProd j)).trans ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_of_subtype new (fun _=>Iff.rfl)]
  have hW : (∏ j : Q,weightENN κ (t (slot j)))=
      ∏ j : P,if j.val∈new then weightENN κ (t j) else 1 := by
    rw [←Finset.prod_filter]
    apply Finset.prod_bij (fun j _=>slot j)
    · intro j _
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact j.property
    · intro i _ j _ h
      exact Subtype.ext (congrArg (fun j : P=>j.val) h)
    · intro j hj
      exact ⟨⟨j.val,(Finset.mem_filter.mp hj).2⟩,Finset.mem_univ _,Subtype.ext rfl⟩
    · intro i _
      rfl
  rw [hW]
  exact mul_le_mul_left hBudget _

end
end JSP960.TrueFourCycle

