module

public import SATDotNorthMinusGain
public import SATDotNorthMinusLong
public import SATDotNorthMinusActual
@[expose] public section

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

private theorem price_lt_of_natBound (x : ℝ) (s r k : ℕ) (hr : 0 < r)
    (h : s * 100000000 < k * r) (hcost : x * r ≤ s) :
    x < (k : ℝ) / 100000000 := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have h' : (s : ℝ) * 100000000 < (k : ℝ) * r := by exact_mod_cast h
  have ht : x * (r : ℝ) * 100000000 < (k : ℝ) * r :=
    (mul_le_mul_of_nonneg_right hcost (by norm_num : (0 : ℝ) ≤ 100000000)).trans_lt h'
  rw [mul_right_comm x] at ht
  exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 100000000)).mpr
    (lt_of_mul_lt_mul_right ht hr'.le)

section
attribute [local irreducible] Minus.shortPrice Minus.longPrice

theorem short_numeric : Minus.shortPrice V < 0.00000198 := by
  have h : costS actual * 100000000 < 198 * R := by decide +kernel
  calc
    Minus.shortPrice V < (198 : ℝ) / 100000000 :=
      price_lt_of_natBound (Minus.shortPrice V) (costS actual) R 198
        (by decide) h (shortPrice_le V_shape valid_actual)
    _ = 0.00000198 := by norm_num

theorem long_numeric : Minus.longPrice V priorMoment < 0.00000355 := by
  have h : costT actual * 100000000 < 355 * R := by decide +kernel
  calc
    Minus.longPrice V priorMoment < (355 : ℝ) / 100000000 :=
      price_lt_of_natBound (Minus.longPrice V priorMoment) (costT actual) R 355
        (by decide) h (longPrice_le valid_actual)
    _ = 0.00000355 := by norm_num

theorem neg_tail {μ : ChannelLaw} (hc : Calibrated prior μ) {M N : ℕ}
    (hM : 400 ≤ M) (hN : 121 ≤ N) :
    (1 / 0.095) * (∑ s ∈ Ico 98 M, ∑ t ∈ range 26,
      negRead μ s t ^ 2 / negWeight s) < 0.00000198 ∧
    (∑ s ∈ Ico 2 M, ∑ t ∈ Ico 26 N,
      2 * priorMoment (t+1)^2 * negRead μ s t / negWeight s) < 0.00000355 := by
  refine ⟨?_, ?_⟩
  · exact lt_of_le_of_lt (b := Minus.shortPrice V) (negSquare (μ := μ) hc V_shape (M := M) hM) short_numeric
  · exact lt_of_le_of_lt (b := Minus.longPrice V priorMoment)
      (negLinear (μ := μ) hc V_shape (c := priorMoment) (fun _ _ h => gramOldMoment_antitone prior h)
        (gramOldMoment_nonneg prior) V_cap (M := M) (N := N) (by omega) hN) long_numeric

end

#print axioms short_numeric
#print axioms long_numeric
#print axioms neg_tail
end Response.SATSign.Middle.NorthFinite.Arms
