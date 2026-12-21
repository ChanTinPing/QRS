module

public import SATEnergyFixedWindowGeneral
public import SATEnergyFixedWindowRounded
public import SATEnergyActualProjectedProfileDraft
public import SATEnergyFixedWindowPeel
@[expose] public section

/-! Joint selection. The target is the *uncapped* projected marked
exploration. The same admissible integer factory works for all tests
of this fixed radius and all positive-degree profiles in T. No uniform
estimate in the projection, the radius or the physical depth is used. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter Response.ER Finset Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn
attribute [local instance] listSpace listSingle
set_option maxHeartbeats 65000
set_option Elab.async false

variable {Y : Type} [Fintype Y] [Nonempty Y]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
variable (d : ℕ) {φ : LiteralEdgeReport d → Y}

def uncutWords (φ : LiteralEdgeReport d → Y) : Bool → Measure (CountedReport (Bool × Y))
  | false => actualProjectedVariableLaw d φ
  | true => cutActualClauseLaw d φ

abbrev target (hφ : Measurable φ) (pad : Bool × Y) :=
  reading pad (trueRoot d hφ) (fun s => markContinuation (uncutWords d φ s))

abbrev clipped (D : ℕ) (hφ : Measurable φ) (pad : Bool × Y) :=
  reading pad (trueRoot d hφ) (fun s => markContinuation (projectedWords d D φ s))

abbrev integer (D : ℕ) (φ : LiteralEdgeReport d → Y) (pad : Bool × Y) (N : ℕ) :=
  reading pad (roundedRoot d φ pad N) (roundedChild d D φ pad N)

theorem clipped_prob (hφ : Measurable φ) (pad : Bool × Y) (D : ℕ) :
    ∀ q, IsProbabilityMeasure (clipped d D hφ pad q) := by
  refine reading_prob pad (trueRoot d hφ) (fun s => markContinuation (projectedWords d D φ s))
    (draw_prob _ _) (fun s a => ?_)
  let _ := projected_finite d D hφ s
  exact markContinuation_probability _ _

theorem target_prob (hφ : Measurable φ) (pad : Bool × Y) :
    ∀ q, IsProbabilityMeasure (target d hφ pad q) := by
  refine reading_prob pad (trueRoot d hφ) (fun s => markContinuation (uncutWords d φ s))
    (draw_prob _ _) (fun s a => ?_)
  have he : wordSocketLaw (uncutWords d φ s) = wordSocketLaw (projectedWords d 0 φ s) := by
    cases s
    · exact (splitLargeWordLaw_preserves_sockets (actualProjectedVariableLaw d φ) 0).symm
    · rfl
  let _ : IsFiniteMeasure (wordSocketLaw (uncutWords d φ s)) := by
    rw [he]
    exact projected_finite d 0 hφ s
  exact markContinuation_probability _ _

theorem unclip (hφ : Measurable φ) (pad : Bool × Y) (r : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ E : Set (List (AtWordPort (Bool × Y))),
      |(complete (clipped d D hφ pad) r none).real E -
        (complete (target d hφ pad) r none).real E| < ε := by
  refine @tv_of_lower_atoms _ _ _ _ (complete (target d hφ pad) r none) (fun D => complete (clipped d D hφ pad) r none)
    (complete_probability _ r (target_prob d hφ pad))
    (fun D => complete_probability _ r (clipped_prob d hφ pad D))
    (complete_lower (target d hφ pad) (fun D => clipped d D hφ pad) ?_ r none) ε he
  intro q p
  match q with
  | none => exact Eventually.of_forall (fun _ => by simp [target,clipped,reading])
  | some [] => exact Eventually.of_forall (fun _ => by simp [target,clipped,reading])
  | some ((true,_,_)::_) => exact Eventually.of_forall (fun _ => by simp [target,clipped,reading,uncutWords,projectedWords])
  | some ((false,a,_)::_) => exact split_mark_ge (actualProjectedVariableLaw d φ) a p

theorem integer_tv (hφ : Measurable φ) (pad : Bool × Y) (r D : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ E : Set (List (AtWordPort (Bool × Y))),
      |(complete (integer d D φ pad N) r none).real E -
        (complete (clipped d D hφ pad) r none).real E| < ε := by
  refine complete_tv (clipped d D hφ pad) (integer d D φ pad) r (clipped_prob d hφ pad D) ?_
    (fun k _ h => rounded_window d D hφ pad r k h) he
  intro n
  refine reading_prob pad (roundedRoot d φ pad n) (roundedChild d D φ pad n)
    (uniformDraw_prob _ _) (fun s _ => ?_)
  cases s <;> unfold roundedChild <;> infer_instance

theorem joint_selection (hφ : Measurable φ) (pad : Bool × Y) (r : ℕ)
    {ε : ℝ} (he : 0 < ε) (T : Finset Shape) :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∃ (hm : NeZero (integerMacroCount (typedCeil N (actualClWordRates d φ))))
        (hSlack : ActualProfileSlack d D N φ),
        letI := hm
        (∀ a ∈ T, 0 < degree a → ∀ᶠ t : ℕ in atTop,
          (fittedPaperFactoryOfActualProjection d D N hφ hSlack).short t a ≤ ε) ∧
        (∀ E : Set (List (AtWordPort (Bool × Y))),
          |(complete (integer d D φ pad N) r none).real E -
           (complete (target d hφ pad) r none).real E| < ε) := by
  filter_upwards [actualProjectedFactory_short_scales d hφ he T,
    unclip d hφ pad r (half_pos he)] with D hD hu
  filter_upwards [hD, integer_tv d hφ pad r D (half_pos he)] with N hN hTV
  obtain ⟨hm,hSlack,hshort⟩ := hN
  refine ⟨hm,hSlack,hshort,fun E => ?_⟩
  exact lt_of_le_of_lt (abs_sub_le _ ((complete (clipped d D hφ pad) r none).real E) _) ((add_lt_add (hTV E) (hu E)).trans_eq (add_halves _))

#print axioms unclip
#print axioms integer_tv
#print axioms joint_selection
end Response.SATModel.EnergyBridge.WindowTrace
