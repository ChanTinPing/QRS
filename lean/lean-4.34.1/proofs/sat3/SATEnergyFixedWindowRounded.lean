module

public import SATEnergyFixedWindowClauseRoot
@[expose] public section

/-! The two rounded marked-point laws converge on every reachable colour,
for the very same projection, cutoff and integer populations as the root.
This proves uniform-in-event finite-window convergence for replacement
draws. It does not treat without-replacement collisions or changing radii. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter Response.ER Finset Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn
attribute [local instance] listSpace listSingle

abbrev markedIndex {X W : Type} (c : W → ℕ) (w : W → CountedReport X) (a : X)
    (q : {q : CountedWordPorts c w // countedWordPortColour c w q = a}) :
    AtWordPort X := ⟨w q.val.1.1, q.val.2⟩

theorem uniformPoint_marked {X W : Type} [Fintype W] (c : W → ℕ) (w : W → CountedReport X)
    (a : X) (p : AtWordPort X) :
    uniformPoint (markedIndex c w a) p =
      conditionalMarkedColourRead c w a (markedPointProbe w p) := rfl

def markedDraw {X W : Type} [Fintype W] (pad : X) (c : W → ℕ)
    (w : W → CountedReport X) (a : X) :=
  uniformDraw pad (markedIndex c w a)

instance markedDraw_prob {X W : Type} [Fintype W] (pad : X) (c : W → ℕ)
    (w : W → CountedReport X) (a : X) : IsProbabilityMeasure (markedDraw pad c w a) := by
  unfold markedDraw
  infer_instance

theorem marked_draw_tendsto {X W : Type} [Fintype W] (pad : X) (c : ℕ → W → ℕ)
    (w : W → CountedReport X) (a : X) (p : AtWordPort X) {b : ℝ} (hb : 0 < b)
    (h : Tendsto (fun n => conditionalMarkedColourRead (c n) w a (markedPointProbe w p))
      atTop (𝓝 b)) :
    Tendsto (fun n => (markedDraw pad (c n) w a).real {p}) atTop (𝓝 b) := by
  refine uniformDraw_tendsto pad (fun n => markedIndex (c n) w a) p hb ?_
  exact h.congr (fun n => (uniformPoint_marked (c n) w a p).symm)

variable {Y : Type} [Fintype Y] [Nonempty Y]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
variable (d D : ℕ) {φ : LiteralEdgeReport d → Y}

def projectedWords (φ : LiteralEdgeReport d → Y) : Bool → Measure (CountedReport (Bool × Y))
  | false => cutActualVariableLaw d D φ
  | true => cutActualClauseLaw d φ

def roundedChild (φ : LiteralEdgeReport d → Y) (pad : Bool × Y) (n : ℕ) :
    Bool → Bool × Y → Measure (AtWordPort (Bool × Y))
  | false, a => markedDraw pad (actualVariableRoundedRows d D n φ)
      (actualVariableRowsWithDeficit D) a
  | true, a => markedDraw pad (typedCeil n (actualClWordRates d φ))
      exactClauseWord a

theorem projected_finite (hφ : Measurable φ) (s : Bool) :
    IsFiniteMeasure (wordSocketLaw (projectedWords d D φ s)) := by
  cases s
  · let : IsFiniteMeasure (cutActualVariableLaw d D φ) := cutActualVariableLaw_finite d D hφ
    exact sockets_finite (cutActualVariableLaw d D φ) _ (cutActualVariable_degree d D φ)
  · let : IsFiniteMeasure (cutActualClauseLaw d φ) := cutActualClauseLaw_finite d φ
    exact sockets_finite (cutActualClauseLaw d φ) 3 ((cutActualClause_exact_degree d hφ).mono (fun _ h => h.le))

set_option maxHeartbeats 400000 in
theorem roundedChild_atom (hφ : Measurable φ) (pad : Bool × Y)
    (s : Bool) (a : Bool × Y) (hn : wordSocketLaw (projectedWords d D φ s) {a} ≠ 0)
    (p : AtWordPort (Bool × Y)) (hp : 0 < (markContinuation (projectedWords d D φ s) a).real {p}) :
    Tendsto (fun n => (roundedChild d D φ pad n s a).real {p}) atTop
      (𝓝 ((markContinuation (projectedWords d D φ s) a).real {p})) := by
  let _ := projected_finite d D hφ s
  have ha : 0 < (wordSocketLaw (projectedWords d D φ s)).real {a} :=
    ENNReal.toReal_pos hn (measure_ne_top _ _)
  cases s
  · simp only [projectedWords,roundedChild] at hn hp ha ⊢
    obtain ⟨hD,he⟩ := live_read hn hp (cutActualVariable_degree d D φ)
    refine marked_draw_tendsto pad (fun n => actualVariableRoundedRows d D n φ)
      (actualVariableRowsWithDeficit D) a p hp ?_
    exact actualRoundedVariableColour_atom_tendsto d D hφ a ha ⟨p.1,hD⟩ p.2 he
  · simp only [projectedWords,roundedChild] at hn hp ha ⊢
    obtain ⟨h3,he⟩ := live_read hn hp (cutActualClause_exact_degree d hφ)
    refine marked_draw_tendsto pad (fun n => typedCeil n (actualClWordRates d φ))
      exactClauseWord a p hp ?_
    exact actualRoundedClauseColour_atom_tendsto d hφ a ha ⟨⟨p.1,h3.le⟩,h3⟩ p.2 he

theorem rounded_window (hφ : Measurable φ) (pad : Bool × Y)
    (r k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ E : Set (List (AtWordPort (Bool × Y))),
      |(law (reading pad (roundedRoot d φ pad n) (roundedChild d D φ pad n))
        (expand r) k none).real E -
       (law (reading pad (trueRoot d hφ) (fun s => markContinuation (projectedWords d D φ s)))
        (expand r) k none).real E| < ε := by
  refine queue_events (projectedWords d D φ) ?_ (projected_finite d D hφ) pad
    (trueRoot d hφ) (trueRoot_live d hφ) (roundedRoot d φ pad) (roundedChild d D φ pad)
    ?_ (roundedRoot_atom d hφ pad) (roundedChild_atom d D hφ pad) r k he
  · intro s t
    cases s <;> cases t
    · rfl
    · exact actualCut_socket_exact d D hφ
    · exact (actualCut_socket_exact d D hφ).symm
    · rfl
  · intro n s a
    cases s <;> unfold roundedChild <;> infer_instance

#print axioms roundedChild_atom
#print axioms rounded_window
end Response.SATModel.EnergyBridge.WindowTrace
