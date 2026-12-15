import SATDotNorthMinusGain
import SATDotNorthMinusLong
import SATDotNorthMinusActual

/-! The two genuine Jensen residuals in the finite sections of FINE-CUT.
The integer costs are evaluated from a proved value of the moment packet;
in particular their generator is not a trusted oracle. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Arms
open Response.SAT Response.SATSign.DotMoment
open Response.SATModel.Boundary (prior)
set_option exponentiation.threshold 1024
set_option maxRecDepth 12000
open Finset

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem valid_actual : Valid actual := by
  intro k hk
  rw [← packed_value]
  exact valid_packed hk

theorem short_numeric : Minus.shortPrice V < 0.00000198 := by
  have h : costS actual * 100000000 < 198 * R := by decide +kernel
  have h' : (costS actual:ℝ) * 100000000 < 198 * R := by exact_mod_cast h
  have hp : (0:ℝ) < R := Nat.cast_pos.mpr (by decide)
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [shortPrice_le V_shape valid_actual,h']

theorem long_numeric : Minus.longPrice V priorMoment < 0.00000355 := by
  have h : costT actual * 100000000 < 355 * R := by decide +kernel
  have h' : (costT actual:ℝ) * 100000000 < 355 * R := by exact_mod_cast h
  have hp : (0:ℝ) < R := Nat.cast_pos.mpr (by decide)
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [longPrice_le valid_actual,h']

theorem neg_tail {μ : ChannelLaw} (hc : Calibrated prior μ) {M N : ℕ}
    (hM : 400 ≤ M) (hN : 121 ≤ N) :
    (1 / 0.095) * (∑ s ∈ Ico 98 M, ∑ t ∈ range 26,
      negRead μ s t ^ 2 / negWeight s) < 0.00000198 ∧
    (∑ s ∈ Ico 2 M, ∑ t ∈ Ico 26 N,
      2 * priorMoment (t+1)^2 * negRead μ s t / negWeight s) < 0.00000355 := by
  refine ⟨(negSquare hc V_shape hM).trans_lt short_numeric,?_⟩
  exact (negLinear hc V_shape (fun _ _ h => gramOldMoment_antitone prior h)
    (gramOldMoment_nonneg prior) V_cap (by omega) hN).trans_lt long_numeric

#print axioms short_numeric
#print axioms long_numeric
#print axioms neg_tail
end Response.SATSign.Middle.NorthFinite.Arms
