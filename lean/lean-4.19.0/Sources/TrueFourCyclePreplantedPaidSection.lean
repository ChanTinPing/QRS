module

public import TrueFourCyclePinnedSectionsNoRead
public import TrueFourCycleActualOccurrenceSuffix
@[expose] public section

/-! A pinned old-face and shape-ban clock is untouched by the genuine
reduced assays. Their section is therefore priced by the same cavity
calls, with no conditioning penalty and no extra row deletion. The
remaining effective lane clocks can be paid on their own product. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Replay JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

variable {J Rep A : Type*} [Fintype J] [Fintype Rep] [Fintype A]
variable {g : Graph} {os : List Offer}

def physicalShapeReadKey (F : LabelledPlane PhysicalShapeNode) (B : ℕ)
    (pick : J→Offer→Rep) :
    (Σ _ : J,Address Unit g (trimOffers os F.shapeBan) B)→ (OfferType os×Rep) :=
  fun z => (thinType F.shapeBan z.2.2,pick z.1 z.2.2.val)

theorem preplanted_shape_old_section_paid
    (F : LabelledPlane PhysicalShapeNode) (B k : ℕ) (seed : Finset Edge)
    (key : A↪(OfferType os×Rep)) (dummy : freeIndices key) (pins : A→ℝ)
    (hKey : ∀ a,enabled seed (key a).1.val=false ∨ (key a).1.val∈F.shapeBan)
    (q : J→ShapeAssayRequest) (t : J→ℝ) (pick : J→Offer→Rep)
    (L : Set (freeIndices key→ℝ))
    (hOld : ∀ z∈L,
      let run (j : J) (_ : Unit) := (shapeReplayScanner (g:=g) (os:=os) F B k (t j) (q j)).run
        (fun a=>overwritePinned key pins z ((thinType F.shapeBan a.2),pick j a.2.val))
      certifiedFiber run (fun z=>z.2.2.val) () ∧
      ∀ j a,a∈(run j ()).1 → enabled seed a.2.val=true) :
    PriorityClockLaw.clockMeasure clockMeasure L ≤
      ∏ j, callMass (rootCall (g:=g) (os:=trimOffers os F.shapeBan) (L:=B) () (requestHostFocus g (q j))) k (t j) := by
  classical
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let W := Address Unit g (trimOffers os F.shapeBan) B
  let phys : (Σ _ : J,W)→OfferType os×Rep := physicalShapeReadKey F B pick
  let P (j : J) := shapeReplayScanner (g:=g) (os:=os) F B k (t j) (q j)
  let proj (v : OfferType os×Rep) : Offer := v.1.val
  have hNec (x : freeIndices key→ℝ) (hx : x∈L) :
      certifiedFiber (fun j z => (P j).run (fun a=>overwritePinned key pins z (phys ⟨j,a⟩))) phys x ∧
      (∀ j a, a∈((P j).run (fun b=>overwritePinned key pins x (phys ⟨j,b⟩))).1 →
        phys ⟨j,a⟩∉range key) := by
    obtain ⟨hC,hE⟩ := hOld x hx
    let run (j : J) (_ : Unit) := (P j).run (fun a=>overwritePinned key pins x (phys ⟨j,a⟩))
    refine ⟨certifiedFiber_refine_key run (fun z=>z.2.2.val) phys proj (fun _=>rfl) () hC,?_⟩
    intro j a ha hi
    obtain ⟨c,hc⟩ := hi
    have hV : (key c).1.val=a.2.val := congrArg proj hc
    rcases hKey c with hp|hp
    · exact Bool.noConfusion ((hE j a ha).symm.trans (hV ▸ hp))
    · exact ((mem_trim_iff _ _ _).mp (List.mem_toFinset.mp a.2.property)).2 (hV ▸ hp)
  have hAux := pinned_section_assays_upper key dummy pins clockMeasure P phys
    (fun j => scanner_measurable (fun z : W→ℝ => z) (fun a => measurable_pi_apply a)
      _ _ (fun _ => t j) measurable_const _)
    (fun j => scanner_measurable (fun z : freeIndices key→ℝ => fun a : W => z (freeOrDummy key dummy (phys ⟨j,a⟩)))
      (fun a => measurable_pi_apply (freeOrDummy key dummy (phys ⟨j,a⟩))) _ _
        (fun _ => t j) measurable_const _) L hNec
  refine hAux.trans_eq ?_
  apply Finset.prod_congr rfl
  intro j _
  unfold PriorityClockLaw.clockMeasure
  exact shapeReplay_probability_eq_callMass F B k (t j) (q j)

end
end JSP960.TrueFourCycle

