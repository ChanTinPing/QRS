module

public import TrueFourCyclePreplantedPaidSection
@[expose] public section

/-! One fixed genuine stopped certificate and its independent
post-diagnostic occurrence tails pay the same strictly ordered clock
vector. The old part is never conditioned on the stop having happened;
only its declared paid coordinates are fixed. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Replay JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

variable {Rep A : Type*} [Fintype Rep] [Fintype A]
variable {g : Graph} {os : List Offer}

abbrev EffectiveOldSlot {m : ℕ} (old : Finset (Fin m)) := {j : Fin m // j∈old}

def stoppedPhysicalOldSection {m : ℕ} (old : Finset (Fin m))
    (F : LabelledPlane PhysicalShapeNode) (B k : ℕ) (seed : Finset Edge)
    (key : A↪(OfferType os×Rep)) (pins : A→ℝ)
    (q : EffectiveOldSlot old→ShapeAssayRequest) (pick : EffectiveOldSlot old→Offer→Rep)
    (x : Fin m→ℝ) : Set (freeIndices key→ℝ) := by
  classical
  exact if ∀ j,x j∈Icc (0:ℝ) 1 then
    {z |
      let run (j : EffectiveOldSlot old) (_ : Unit) :=
        (shapeReplayScanner (g:=g) (os:=os) F B k (x j.val) (q j)).run
          (fun a=>overwritePinned key pins z (thinType F.shapeBan a.2,pick j a.2.val))
      certifiedFiber run (fun z=>z.2.2.val) () ∧
        (∀ j a,a∈(run j ()).1 → enabled seed a.2.val=true)}
    else ∅

theorem stopped_physical_old_section_paid {m : ℕ} (old : Finset (Fin m))
    (F : LabelledPlane PhysicalShapeNode) (B k : ℕ) (seed : Finset Edge)
    (key : A↪(OfferType os×Rep)) (dummy : freeIndices key) (pins : A→ℝ)
    (hKey : ∀ a,enabled seed (key a).1.val=false ∨ (key a).1.val∈F.shapeBan)
    (q : EffectiveOldSlot old→ShapeAssayRequest) (pick : EffectiveOldSlot old→Offer→Rep)
    (x : Fin m→ℝ) (D : ℝ) (β : ℝ≥0∞)
    (hQ : ∀ j : EffectiveOldSlot old,∀ t∈Icc (0:ℝ) 1,
      callMass (rootCall (g:=g) (os:=trimOffers os F.shapeBan) (L:=B) () (requestHostFocus g (q j))) k t
        ≤ β*weightENN D t) :
    PriorityClockLaw.clockMeasure clockMeasure
      (stoppedPhysicalOldSection (g:=g) old F B k seed key pins q pick x) ≤
      β^old.card * ∏ j∈old,weightENN D (x j) := by
  classical
  by_cases hU : ∀ j,x j∈Icc (0:ℝ) 1
  · unfold stoppedPhysicalOldSection
    rw [ite_eq_left hU]
    refine (preplanted_shape_old_section_paid F B k seed key dummy pins hKey q
      (fun j=>x j.val) pick _ (fun _ hz=>hz)).trans ?_
    refine (Finset.prod_le_prod (fun j _=>hQ j (x j.val) (hU j.val))).trans_eq ?_
    rw [Finset.prod_mul_distrib]
    have hC : (Finset.univ : Finset (EffectiveOldSlot old)).card=old.card :=
      Finset.card_univ.trans (Fintype.card_of_subtype old fun _=>Iff.rfl)
    change (∏ _ : EffectiveOldSlot old,β) * (∏ j : EffectiveOldSlot old,weightENN D (x j.val)) = _
    rw [Finset.prod_const,hC,Finset.prod_subtype old (fun _=>Iff.rfl)]
  · unfold stoppedPhysicalOldSection
    rw [ite_eq_right hU,measure_empty]
    exact zero_le

theorem fixed_preplanted_old_and_occurrence_suffix_paid {m : ℕ} (old : Finset (Fin m))
    (F : LabelledPlane PhysicalShapeNode) (B k : ℕ) (seed : Finset Edge)
    (key : A↪(OfferType os×Rep)) (dummy : freeIndices key)
    (hKey : ∀ a,enabled seed (key a).1.val=false ∨ (key a).1.val∈F.shapeBan)
    (pins : (Fin m→ℝ)→A→ℝ)
    (q₀ : EffectiveOldSlot old→ShapeAssayRequest) (pick : EffectiveOldSlot old→Offer→Rep)
    (q₁ : EffectiveLateSlot old→Bool→ShapeAssayRequest)
    (D : ℝ) (hD : 0<D) (β₀ β₁ : ℝ≥0∞)
    (hOld : ∀ j : EffectiveOldSlot old,∀ t∈Icc (0:ℝ) 1,
      callMass (rootCall (g:=g) (os:=trimOffers os F.shapeBan) (L:=B) () (requestHostFocus g (q₀ j))) k t
        ≤ β₀*weightENN D t)
    (hNew : ∀ j : EffectiveLateSlot old,∀ t∈Icc (0:ℝ) 1,
      callMass (rootCall (g:=g) (os:=trimOffers os F.shapeBan) (L:=B) () (requestHostFocus g (q₁ j false))) k t *
      callMass (rootCall (g:=g) (os:=trimOffers os F.shapeBan) (L:=B) () (requestHostFocus g (q₁ j true))) k t
        ≤ β₁*weightENN D t)
    {E : Set ((Fin m→ℝ)×((freeIndices key→ℝ)×
      ((EffectiveLateSlot old×Bool)→PrivateShapeTape g os F B)))}
    (hE : MeasurableSet E)
    (hOrder : ∀ x : Fin m→ℝ, ¬StrictMono x → Prod.mk x ⁻¹' E=∅)
    (hCover : ∀ x : Fin m→ℝ, StrictMono x →
      Prod.mk x ⁻¹' E ⊆ stoppedPhysicalOldSection (g:=g) old F B k seed key (pins x) q₀ pick x ×ˢ
        freshEffectiveTwoLaneSection old F B k q₁ x) :
    let ν := (PriorityClockLaw.clockMeasure clockMeasure : Measure (freeIndices key→ℝ))
    let ρ := Measure.pi (fun _ : EffectiveLateSlot old×Bool => privateShapeTapeLaw g os F B)
    ((Measure.pi (fun _ : Fin m=>clockMeasure)).prod (ν.prod ρ)) E ≤
      (β₀^old.card * β₁^((Finset.univ\old).card)) *
      ((ENNReal.ofReal (paidWindowMass D 1))^m * (m.factorial : ℝ≥0∞)⁻¹) := by
  intro ν ρ
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : IsProbabilityMeasure ν := by unfold ν PriorityClockLaw.clockMeasure; infer_instance
  exact true_cut_paid_chain_with_two_occurrence_lanes ν D hD m old F B k q₁ hE
    (fun x=>stoppedPhysicalOldSection (g:=g) old F B k seed key (pins x) q₀ pick x)
    (β₀^old.card) β₁ hOrder hCover
    (fun x _=>stopped_physical_old_section_paid old F B k seed key dummy (pins x) hKey q₀ pick x D β₀ hOld) hNew

end
end JSP960.TrueFourCycle

