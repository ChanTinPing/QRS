module

public import SATEnergyClockCapsApprox
@[expose] public section

/-!
# One common capped physical repair rule at the actual planted clause

All three endpoints use the same path-cap list and the same repaired
clock history. An endpoint never inspects the root clause designation
when it reads out its value. The cap construction avoids a claim that
the unbounded least closure is already a deterministic-radius rule.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter Response.ER
namespace Response.SATModel.EnergyBridge

def physicalAssignFrom (w : RootClockWorld) (H : ActualHistory) (L : ℕ) (v : PhysicalRootVariable) : Bool :=
  match sceneHardMark w.1 v with
  | some b => b
  | none => clockBit L (fullTrueVariableReq w H v) (fun t => (w.2.1 v t).2) (w.2.2 v)

theorem physicalAssignFrom_actual (w : RootClockWorld) (L : ℕ) (v : PhysicalRootVariable) :
    physicalAssignFrom w (actualClockHistory w L) L v = actualRootAssignment w L v := rfl

theorem physicalAssignFrom_read (w : RootClockWorld) (L : ℕ) (v : PhysicalRootVariable) :
    ClockFiniteRead w (fun H => physicalAssignFrom w H L v) := by
  unfold physicalAssignFrom
  cases hs : sceneHardMark w.1 v with
  | some b => exact ClockFiniteRead.const b
  | none =>
    exact ClockFiniteRead.readClockBit (fun H => fullTrueVariableReq w H v) L _ _
      (fun t b => ClockFiniteRead.readVariableReq v t.val b)

theorem physicalAssignFrom_measurable (H : RootClockWorld → ActualHistory) (hH : historyMeasurable H)
    (L : ℕ) (v : PhysicalRootVariable) :
    Measurable (fun w => physicalAssignFrom w (H w) L v) := by
  have hreq (r : ℕ) (b : Bool) : Measurable (fun w => fullTrueVariableReq w (H w) v r b) :=
    (trueProposal_measurable v r b).or (Measurable.exists (fun e =>
      measurable_const.and (measurable_const.and (hH e r))))
  have hTie (t : ℕ) : Measurable (fun w : RootClockWorld => (w.2.1 v t).2) :=
    measurable_snd.comp ((measurable_pi_apply t).comp ((measurable_pi_apply v).comp
      (measurable_fst.comp measurable_snd)))
  have hF : Measurable (fun w : RootClockWorld => w.2.2 v) :=
    (measurable_pi_apply v).comp (measurable_snd.comp measurable_snd)
  have hb := clockBit_measurable _ L hreq _ hTie _ hF
  let pick : Option Bool × Bool → Bool := fun q => q.1.getD q.2
  have hp : Measurable pick := measurable_of_finite _
  have he : (fun w => physicalAssignFrom w (H w) L v) = (fun w =>
      pick (sceneHardMark w.1 v,clockBit L (fullTrueVariableReq w (H w) v)
        (fun t => (w.2.1 v t).2) (w.2.2 v))) := by
    funext w
    unfold physicalAssignFrom pick
    cases sceneHardMark w.1 v <;> rfl
  rw [he]
  exact hp.comp (((sceneHardMark_measurable v).comp measurable_fst).prodMk hb)

def physicalFailureFrom (w : RootClockWorld) (H : ActualHistory) (L : ℕ) : Bool :=
  decide (∀ j : Fin 3,physicalAssignFrom w H L (namedRootPort none j).1 ≠ (namedRootPort none j).2)

theorem physicalFailureFrom_read (w : RootClockWorld) (L : ℕ) :
    ClockFiniteRead w (fun H => physicalFailureFrom w H L) :=
  ClockFiniteRead.composeFinite (fun j : Fin 3 => physicalAssignFrom_read w L (namedRootPort none j).1)
    (fun bits : Fin 3 → Bool => decide (∀ j,bits j ≠ (namedRootPort none j).2))

theorem physicalFailureFrom_measurable (H : RootClockWorld → ActualHistory) (hH : historyMeasurable H)
    (L : ℕ) : Measurable (fun w => physicalFailureFrom w (H w) L) := by
  let g : (Fin 3 → Bool) → Bool := fun bits => decide (∀ j,bits j ≠ (namedRootPort none j).2)
  have hG : Measurable g := measurable_of_finite _
  have hm : Measurable (fun w : RootClockWorld => fun j : Fin 3 =>
      physicalAssignFrom w (H w) L (namedRootPort none j).1) :=
    Measurable.of_eval (fun j => physicalAssignFrom_measurable H hH L (namedRootPort none j).1)
  exact hG.comp hm

def cappedRootFailure (caps : List ℕ) : Set RootClockWorld :=
  {w | physicalFailureFrom w (replayClockCaps w 0 caps (actualClockHistory w 0)) caps.length = true}

theorem cappedRootFailure_le (δ : UnitInterval) (L : ℕ) {ε : ℝ≥0∞} (hε : 0<ε) :
    ∃ caps : List ℕ, caps.length=L ∧
      actualRootClockLaw δ (cappedRootFailure caps) <
        actualRootClockLaw δ (actualRootFailureSet L)+ε := by
  obtain ⟨caps,hL,he⟩ := physicalClock_caps_approx (actualRootClockLaw δ) L hε
    (fun w H => physicalFailureFrom w H L) (fun w => physicalFailureFrom_read w L)
    (fun H hm => physicalFailureFrom_measurable H hm L)
  let E := {w | physicalFailureFrom w (replayClockCaps w 0 caps (actualClockHistory w 0)) L ≠
    physicalFailureFrom w (actualClockHistory w L) L}
  have hsub : cappedRootFailure caps ⊆ actualRootFailureSet L ∪ E := by
    intro w hw
    change physicalFailureFrom w (replayClockCaps w 0 caps (actualClockHistory w 0)) caps.length = true at hw
    rw [hL] at hw
    by_cases h : w ∈ E
    · exact Or.inr h
    · have hEq := Classical.byContradiction (fun hn => h (hn : w ∈ E))
      change physicalFailureFrom w (replayClockCaps w 0 caps (actualClockHistory w 0)) L =
        physicalFailureFrom w (actualClockHistory w L) L at hEq
      rw [hEq] at hw
      apply Or.inl
      have hh : ∀ j : Fin 3,physicalAssignFrom w (actualClockHistory w L) L (namedRootPort none j).1 ≠
          (namedRootPort none j).2 := by
        unfold physicalFailureFrom at hw
        exact of_decide_eq_true hw
      exact hh
  exact ⟨caps,hL,((measure_mono hsub).trans (measure_union_le _ _)).trans_lt
    (ENNReal.add_lt_add_left (measure_ne_top _ _) he)⟩

#print axioms physicalAssignFrom_read
#print axioms cappedRootFailure_le
end Response.SATModel.EnergyBridge
