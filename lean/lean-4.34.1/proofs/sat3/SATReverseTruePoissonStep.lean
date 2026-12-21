module

public import SATReverseBareWarning
public import SATEnergyActualPoissonAE
@[expose] public section

/-! Physical unassigned reverse-warning transfer for XXV (8)–(9).
The actual local cover is an explicit input.  Both inserted endpoints
are the original iid child pair; a successful child is not resampled. -/

open scoped Classical
open MeasureTheory ProbabilityTheory Filter Response.ER
open Response.SATModel.EnergyBridge Response.SATModel
open Response.SATSign.Schur

namespace Response.SATModel.ReverseReport
noncomputable section

def bareRound : NorthRoundState WholeHalf :=
  noAssignments (actualNorthRound (⟨0,by norm_num,by norm_num⟩ : UnitInterval) (0 : Fin 3) 0)

theorem bareRound_calibrated : bareRound.Calibrated wholeBareLaw :=
  noAssignments_calibrated _ _ (actualNorthRound_bareLaw _ _ _)

/-- Layerwise a.e. last-slot cover in the physical opposite-sign Poisson
list.  The removed slot and untouched add-on use the very same sample. -/
def actualBareCover (next prev : WholeHalf → ℝ) : Prop :=
  ∀ k, ∀ᵐ x ∂(piReport wholeChildPrior.toMeasure k).prod wholeStarArm.toMeasure,
    bareRound.witness (reconstructBareOpp k x)*next (reconstructBareOpp k x) ≤
      conditionalListMark
        (fun j z => bareRound.twoMarks prev (reconstructBareOpp j (z.2,x.2),z.1)) k x.1

def barePaidMean (next : WholeHalf → ℝ) : ℝ :=
  ∫ s, bareRound.witness s*next s ∂wholeBareLaw

theorem actual_naked_travel_step (next prev : WholeHalf → ℝ)
    (hNext : Measurable next) (hPrev : Measurable prev)
    (nextRange : ∀ s,next s ∈ Set.Icc 0 (bareRound.C s))
    (prevRange : ∀ s,prev s ∈ Set.Icc 0 (bareRound.C s))
    (cover : actualBareCover next prev) :
    barePaidMean next ≤ (97/100:ℝ)*barePaidMean prev := by
  let T := bareRound
  have cv : ∀ k,∀ᵐ x ∂(piReport wholeChildPrior.toMeasure k).prod wholeStarArm.toMeasure,
      T.witness (reconstructBareOpp k x)*next (reconstructBareOpp k x) ≤
        (fun _ : WholeHalf => (0:ℝ)) (reconstructBareOpp k x) +
        conditionalListMark (fun j z => T.twoMarks prev (reconstructBareOpp j (z.2,x.2),z.1)) k x.1 := by
    intro k
    simpa [T] using cover k
  have he := actual_poisson_state_cover_ae wholeChildPrior.toMeasure wholeStarArm.toMeasure
    reconstructBareOpp reconstructBareOpp_measurable
    (fun s => T.witness s*next s) (fun _ => (0:ℝ)) (T.twoMarks prev)
    (T.measWitness.mul hNext) measurable_const (T.measurable_twoMarks prev hPrev)
    (T.witness_times_request nextRange) (fun _ => (show (0:ℝ) ∈ Set.Icc 0 0 from ⟨le_rfl,le_rfl⟩))
    (T.twoMarks_range prev prevRange) Boundary.rate_pos.le cv
  dsimp only at he
  rw [wholeBare_reconstructed_Poisson,integral_zero,zero_add] at he
  change _ ≤ Boundary.rate * (∫ s,∫ a,T.twoMarks prev (s,a) ∂wholeBareLaw.prod wholeBareLaw ∂wholeBareLaw) at he
  rw [T.integrated_twoMarks prev wholeBareLaw hPrev prevRange] at he
  have hB (s : WholeHalf) : T.roundOperator wholeBareLaw s ≤ (97/100:ℝ)*T.witness s :=
    T.actual_AV_response_le wholeBareLaw bareRound_calibrated (T.U_range s)
  have hB0 (s : WholeHalf) : 0 ≤ T.roundOperator wholeBareLaw s :=
    T.response_nonneg wholeBareLaw _ _ (mul_nonneg (by norm_num) Boundary.density_pos.le) (T.U_range s)
  have iHG := NorthRoundState.integrable_unit_variable wholeBareLaw (T.measWitness.mul hPrev)
    (T.witness_times_request prevRange)
  have iGB := NorthRoundState.integrable_unit_variable wholeBareLaw (hPrev.mul (T.measRoundOperator wholeBareLaw)) (fun s => by
    refine ⟨mul_nonneg (prevRange s).1 (hB0 s),?_⟩
    calc
      _ ≤ prev s*((97/100:ℝ)*T.witness s) := mul_le_mul_of_nonneg_left (hB s) (prevRange s).1
      _ ≤ prev s*T.witness s := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (le_trans (by norm_num) (northWitnessEval_range (T.U_range s)).1)
          (by norm_num)) (prevRange s).1
      _ ≤ 1 := by rw [mul_comm]; exact (T.witness_times_request prevRange s).2)
  unfold barePaidMean
  refine he.trans ?_
  rw [← integral_const_mul]
  exact integral_mono iGB (iHG.const_mul _) (fun s => by
    calc
      _ ≤ prev s*((97/100:ℝ)*T.witness s) := mul_le_mul_of_nonneg_left (hB s) (prevRange s).1
      _ = _ := by ring)

/-- Index zero in this statement is the first step of physical travel
(the distinction matters: at zero physical steps not all roots are soft). -/
theorem actual_naked_travel_decay (G : ℕ → WholeHalf → ℝ)
    (hG : ∀ n, Measurable (G n))
    (hRange : ∀ n s,G n s ∈ Set.Icc 0 (bareRound.C s))
    (hCover : ∀ n,actualBareCover (G (n+1)) (G n)) :
    ∀ n,barePaidMean (G n) ≤ (97/100:ℝ)^n := by
  intro n
  induction n with
  | zero =>
    unfold barePaidMean
    rw [pow_zero]
    have iHG := NorthRoundState.integrable_unit_variable wholeBareLaw (bareRound.measWitness.mul (hG 0))
      (bareRound.witness_times_request (hRange 0))
    calc
      _ ≤ ∫ _s : WholeHalf,(1:ℝ) ∂wholeBareLaw :=
        integral_mono iHG (integrable_const _) (fun s => (bareRound.witness_times_request (hRange 0) s).2)
      _ = _ := by simp
  | succ n ih =>
    calc
      _ ≤ (97/100:ℝ)*barePaidMean (G n) :=
        actual_naked_travel_step _ _ (hG _) (hG _) (hRange _) (hRange _) (hCover _)
      _ ≤ (97/100:ℝ)*(97/100:ℝ)^n :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ,mul_comm]

end
end Response.SATModel.ReverseReport

#print axioms Response.SATModel.ReverseReport.actual_naked_travel_step
#print axioms Response.SATModel.ReverseReport.actual_naked_travel_decay
