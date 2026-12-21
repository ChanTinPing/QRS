module

public import TrueFourCycleFreezeCoreStop
public import TrueFourCycleFiniteOwnedConeGeometry
@[expose] public section

/-! Preset all named-core physical clock values at their actual shared labels.
The preserved first conflict is literally the one in the unmodified exploration;
the corresponding frozen tape law still exposes only unpaid coordinates. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open AnnotatedProgram MeasureTheory
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {O C Rep : Type*} {g : Graph} {os : List Offer}

def finiteCoreValid (core : Finset Offer) (q : FiniteOwnedKey g os Rep) : Prop :=
  q.1.1.val∈core → q.1.2=none

theorem finiteOwnedKey_coreValid (core : Finset Offer)
    (t : OfferType os) (e : HostEdge g) (r : Rep) :
    finiteCoreValid core (finiteOwnedKey core t e r) := by
  intro ht
  change t.val∈core at ht
  simp [finiteOwnedKey,ht]

theorem finiteTimedHistory_coreValid (P : Presentation O C g os) (core : Finset Offer)
    (kind : O→OfferType os) (owner : O→HostEdge g) (D : ℕ) (Js : List (OwnedTimedJob O C Rep)) :
    ValidReads (finiteCoreValid core) (finiteTimedHistory P core kind owner D Js) := by
  induction Js with
  | nil => trivial
  | cons J Js ih =>
    exact ValidReads.bind _ (validReads_relabel _ _ (fun _=>finiteOwnedKey_coreValid _ _ _ _) _) (fun _=>ih)

theorem finiteCorePins_unique (core : Finset Offer) (pins : FinitePhysicalKey os Rep→Option ℝ)
    (hs : ∀ p, pins p≠none → p.1.val∈core)
    (r q : FiniteOwnedKey g os Rep)
    (hr : finiteCoreValid core r) (hq : finiteCoreValid core q)
    (he : finitePhysicalKey r=finitePhysicalKey q) (hp : pins (finitePhysicalKey q)≠none) : r=q := by
  have hT := congrArg Prod.fst he
  have hR := congrArg Prod.snd he
  have hQc : q.1.1.val∈core := hs _ hp
  have hRc : r.1.1.val∈core := by rw [show r.1.1=q.1.1 from hT]; exact hQc
  exact Prod.ext (Prod.ext hT ((hr hRc).trans (hq hQc).symm)) hR

theorem finite_owned_core_preset_keeps_first_alias [DecidableEq Rep]
    (P : Presentation O C g os) (core : Finset Offer)
    (kind : O→OfferType os) (owner : O→HostEdge g) (D : ℕ) (Js : List (OwnedTimedJob O C Rep))
    (pins : FinitePhysicalKey os Rep→Option ℝ) (hp : ∀ p,pins p≠none → p.1.val∈core)
    (x : FiniteOwnedKey g os Rep→ℝ) :
    let U := finiteTimedHistory P core kind owner D Js
    ((U.freezeAnnotated (pins∘finitePhysicalKey)).stopWithMarkers finitePhysicalKey (fun _=>none)).run x =
      (U.stopWithMarkers finitePhysicalKey (fun _=>none)).run (frozenGet (pins∘finitePhysicalKey) x) := by
  intro U
  exact freeze_first_alias_unchanged finitePhysicalKey pins x _ U
    (finiteTimedHistory_coreValid P core kind owner D Js) (finiteCorePins_unique core pins hp)

theorem finite_owned_clock_slices_exact_signed [Fintype O] [Countable C] [Fintype Rep] [DecidableEq Rep]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (P : Presentation O C g os) (core : Finset Offer) (kind : O→OfferType os) (owner : O→HostEdge g)
    (D : ℕ) (Js : List (OwnedTimedJob O C Rep))
    (pins : FinitePhysicalKey os Rep→Option ℝ) (hp : ∀ p,pins p≠none → p.1.val∈core)
    (score : List (Action C O)×(Unit⊕((FiniteOwnedKey g os Rep×Action C O)×
      (FiniteOwnedKey g os Rep×Action C O)))→ℝ) :
    let U := finiteTimedHistory P core kind owner D Js
    let S := U.stopWithMarkers finitePhysicalKey (fun _=>none)
    (∫ x : Tape (FiniteOwnedKey g os Rep) (FinitePhysicalKey os Rep) ℝ,
       score (S.run (frozenGet (pins∘finitePhysicalKey) (fun q=>x (.inr (finitePhysicalKey q)))))
        ∂(PriorityClockLaw.clockMeasure μ)) =
      ∫ x : Tape (FiniteOwnedKey g os Rep) (FinitePhysicalKey os Rep) ℝ,
        score (S.run (frozenGet (pins∘finitePhysicalKey) (fun q=>x (.inl q))))
          ∂(PriorityClockLaw.clockMeasure μ) := by
  intro U S
  have hCoord (bank : FiniteOwnedKey g os Rep → FiniteOwnedKey g os Rep ⊕ FinitePhysicalKey os Rep)
      (q : FiniteOwnedKey g os Rep) :
      Measurable (fun x : Tape (FiniteOwnedKey g os Rep) (FinitePhysicalKey os Rep) ℝ =>
        frozenGet (pins∘finitePhysicalKey) (fun q=>x (bank q)) q) := by
    unfold frozenGet
    cases hp : (pins∘finitePhysicalKey) q <;>
      simp only [Option.getD_none,Option.getD_some]
    · exact measurable_pi_apply _
    · exact measurable_const
  have h := frozen_exact_stopped_signed_of_full_fibers μ finitePhysicalKey U pins score
    (finiteTimedHistory_observed_fibers P core kind owner D Js _
      (hCoord (fun q=>.inr (finitePhysicalKey q))))
    (finiteTimedHistory_observed_fibers P core kind owner D Js _ (hCoord Sum.inl))
  simpa only [U,S,finite_owned_core_preset_keeps_first_alias P core kind owner D Js pins hp] using h

end
end JSP960.TrueFourCycle

