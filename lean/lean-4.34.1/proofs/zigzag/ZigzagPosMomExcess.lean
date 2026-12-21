module

public import ZigzagPosMomPairScreen
public import ZigzagPosMomOccupancy
@[expose] public section

/-! Algebra of the clipped-pair surcharge. The leading log cost
is S/2, plus the count threshold and the clipping allowance. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
variable {x b k f : ℕ} {P : Finset (Block x)}

def fee (x b k : ℕ) (ε : ℝ) :=
  2*(b:ℝ)^2+2*k*(topTilt x k b)^2+ηBound x b k*(x*b)+ε

def leading (x b k : ℕ) (z κ : ℝ) :=
  topPoissonMean x k b/2+(-z+κ)*scale x b k

theorem edge_quadratic (hx : 2 ≤ x) (p : Shape P b k) (pf : (internal P).card = f) :
    (f:ℝ)^2/(2*(ER.pairs x).card) ≤ 2*(b:ℝ)^2 := by
  have n := pairs_pos hx
  have h := internal_card_bound p.dis p.cap
  rw [pf] at h
  apply (div_le_iff₀ (by positivity)).mpr
  have e := pow_le_pow_left₀ (by positivity) h 2
  linarith only [e,mul_le_mul_of_nonneg_right (pair_count_lower hx) (sq_nonneg (b:ℝ))]

set_option maxHeartbeats 1000000 in
theorem excess_le (hx : 2 ≤ x) (hk : 0 < k) (p : Shape P b k) (pf : (internal P).card = f)
    (βs : topTilt x k b ≤ 1/2) (ηn : 0 ≤ ηBound x b k) (z κ ε : ℝ) :
    excess x b k f z κ ε ≤ exp (leading x b k z κ+fee x b k ε) := by
  let β := topTilt x k b
  have pp : 0 < 1-β := by unfold β;linarith
  have eq : (1-topTilt x k b)^k = exp (k*log (1-β)) := by
    rw [exp_natCast_mul,exp_log pp]
  have r : (k:ℝ)*β = topPoissonMean x k b := by
    unfold β topTilt
    rw [mul_comm,div_mul_cancel₀ _ (by exact_mod_cast hk.ne')]
  have u := internal_card_bound p.dis p.cap
  rw [pf] at u
  have t := mul_le_mul_of_nonneg_left (log_lower (tilt_nn x k b) βs) (Nat.cast_nonneg (α:=ℝ) k)
  have a := edge_quadratic hx p pf
  unfold excess highGraphSingleBenchmark cutoff
  rw [eq,one_div_pow,show (2:ℝ)^f = exp (f*log 2) by
    rw [exp_natCast_mul,exp_log (by norm_num : (0:ℝ)<2)]]
  rw [one_div,← exp_neg,← exp_add,← exp_add,← exp_sub,← exp_sub,← exp_add]
  refine exp_le_exp.mpr ?_
  unfold leading fee
  unfold β at *
  simp only [neg_div]
  linarith only [t,r,a,mul_le_mul_of_nonneg_left u ηn]

#print axioms excess_le
end CountGate

end Response.Zigzag.Replica.FibreRepair
