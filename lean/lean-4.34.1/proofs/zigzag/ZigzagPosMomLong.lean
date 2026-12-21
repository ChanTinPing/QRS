module

public import ZigzagPosMomFee
public import ZigzagRepairNextSetup
@[expose] public section

/-! The two pieces of the large-overlap estimate both fit inside
the count-dependent allowance from the partition profile. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate

def Enough {x : ℕ} (P : Finset (Block x)) (b k : ℕ) (z κ : ℝ) :=
  leading x b k z (2*κ) ≤ log (Witness.expectedPartitions b P)

set_option maxHeartbeats 1400000 in
theorem long_window {x b k : ℕ → ℕ} {δ ε κ : ℝ}
    (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (lo : 1/3 < δ) (hi : δ ≤ 1/2) (z : ℝ) (kp : 0 < κ) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ {P : Finset (Block (x i))} {f : ℕ}, Shape P (b i) (k i) →
      (internal P).card = f → P.card ≤ x i → Witness.points P = x i → Enough P (b i) (k i) z κ →
      excess (x i) (b i) (k i) f z κ ε * Witness.largeBound P (b i) 0 (Witness.charge (x i)) 0 ≤ ε := by
  have ee : 0 < κ/2 := by positivity
  have sm := (topTilt_order h hk).smaller (OrderAt.fixed h.large
    (by norm_num : (0:ℝ)<1/2)) h.large (by linarith)
  have grow := ((OrderAt.fixed h.large ee).mul (scale_order h hk)).grows h.large (by linarith)
  have ready := Witness.ready_window h (by norm_num : (1:ℝ)/8 < 3/4) (by norm_num)
    (by norm_num : (0:ℝ) < 3/4) ep
  filter_upwards [peak_geometry h,hk.pos,sm,(eta_order h hk).pos,fee_window h hk lo hi ee ep,
    leading_window h hk lo z (2*κ),ready,grow.eventually (eventually_ge_atTop (-log (ε/2)))]
    with i geom ki small en feeB lead r big P f p pf count size enough
  let D := Witness.charge (x i)
  let C := Witness.slotExponent (b i) D
  let A := leading (x i) (b i) (k i) z κ
  let B := leading (x i) (b i) (k i) z (2*κ)
  let F := fee (x i) (b i) (k i) ε
  have u : excess (x i) (b i) (k i) f z κ ε ≤ exp (A+F) :=
    excess_le (by omega) (by exact_mod_cast ki) p pf small.le en.le z κ ε
  have npos : 0 < (x i:ℝ) := by exact_mod_cast geom.1
  have card : (P.card:ℝ)+1 ≤ exp (1+b i) := by
    have t := exp_le_exp.mpr r.logN
    rw [exp_log npos] at t
    have v : (1:ℝ)+1 ≤ exp 1 := add_one_le_exp 1
    rw [exp_add]
    have w : (1:ℝ) ≤ exp (b i) := one_le_exp_iff.mpr (by positivity)
    linarith only [mul_le_mul_of_nonneg_right v (exp_pos (b i:ℝ)).le,t,w,
      Nat.cast_le (α:=ℝ) |>.mpr count]
  have a : Witness.discount (Witness.points P) (b i) ≤ exp (-B) := by
    rw [size]
    exact (r.exponent (by linarith)).trans (exp_le_exp.mpr (neg_le_neg lead))
  have d : 1/Witness.expectedPartitions (b i) P ≤ exp (-B) := by
    have v := exp_le_exp.mpr (neg_le_neg enough)
    rw [exp_neg (log _),exp_log (Witness.expectedPartitions_pos ..),← one_div] at v
    exact v
  have q : Witness.longFactor P (b i) 0 0 ≤ 2*exp (-B) := by
    unfold Witness.longFactor
    rw [pow_zero,one_mul,mul_zero,exp_zero]
    linarith only [a,d]
  unfold Witness.largeBound
  have n := Witness.longFactor_pos P (b i) 0 0
  refine (mul_le_mul u (mul_le_mul (mul_le_mul_of_nonneg_right card (exp_pos C).le) q n.le
    (by positivity)) (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add,mul_left_comm _ (2:ℝ),← exp_add,mul_left_comm _ (2:ℝ),← exp_add,
    mul_comm (2:ℝ),← le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  apply (le_log_iff_exp_le (by positivity : 0 < ε/2)).mp
  change F+(1+b i)+C ≤ κ/2*scale (x i) (b i) (k i) at feeB
  change -log (ε/2) ≤ κ/2*scale (x i) (b i) (k i) at big
  unfold A B leading
  linarith only [feeB,big]

#print axioms long_window
end CountGate

end Response.Zigzag.Replica.FibreRepair
