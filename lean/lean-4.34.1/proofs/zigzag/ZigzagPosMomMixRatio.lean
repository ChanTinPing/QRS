module

public import ZigzagPosMomMix
@[expose] public section

/-! Normalize the gated pair by the common benchmark. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
set_option maxHeartbeats 800000 in
theorem mix_ratio {x k b f : ℕ} (hb : 3 ≤ b) (P Q : Finset (Block x))
    (p : (internal P).card = f) (q : (internal Q).card = f) (hp : 0 < (ER.pairs x).card)
    {Θ r ε : ℝ} (ep : 0 < ε) (c : Choice x b k Θ r ε) (sp : Shape P b k) (sq : Shape Q b k)
    (cap : |2*(f:ℝ)/(ER.pairs x).card| ≤ Θ) :
    let g := (internal P ∩ internal Q).card
    let T := 2*(f:ℝ)/(ER.pairs x).card
    cutPair b k P Q T r/(highGraphSingleBenchmark x k b f)^2 ≤
      (tail x b r+2*ε)*((2:ℝ)^g*exp (-(f:ℝ)^2/(ER.pairs x).card+T*g+ε)*
        highPairMarkRatio (topBlocks P b ∪ topBlocks Q b) k b) := by
  intro g T
  let R := internal P ∪ internal Q
  let N := ((ER.pairs x).card:ℝ)
  let B := -(R.card:ℝ)*log 2-T*R.card+N*T^2/2+ε
  have np : 0 < N := by unfold N; exact_mod_cast hp
  have sum : (R.card:ℝ)+g = 2*(f:ℝ) := by
    have e := card_union_add_card_inter (internal P) (internal Q)
    rw [p,q] at e
    unfold g R
    exact_mod_cast (by omega : (internal P ∪ internal Q).card+(internal P ∩ internal Q).card = 2*f)
  have m := mix_upper hb ep c sp sq cap
  refine (div_le_div_of_nonneg_right m (sq_nonneg _)).trans_eq ?_
  rw [mul_div_assoc]
  congr 1
  have eqBase :
      (highGraphSingleBenchmark x k b f)^2 =
        exp (-2*(f:ℝ)*log 2-(f:ℝ)^2/N)*(1-topTilt x k b)^(2*k) := by
    unfold highGraphSingleBenchmark
    have eq : (1/2:ℝ)^f = exp (-(f:ℝ)*log 2) := by
      rw [show -(f:ℝ)*log 2 = (f:ℝ)*(-log 2) by ring,exp_natCast_mul,exp_neg,exp_log (by norm_num : (0:ℝ)<2),one_div]
    rw [eq,mul_pow,mul_pow,← exp_natCast_mul,← exp_natCast_mul,← exp_add,← pow_mul,Nat.mul_comm k 2]
    congr 2
    unfold N
    ring
  rw [eqBase,highPairMarkRatio]
  have e : B-(-2*(f:ℝ)*log 2-(f:ℝ)^2/N) =
      (g:ℝ)*log 2-(f:ℝ)^2/N+T*g+ε := by
    unfold B T
    change -((R.card:ℝ))*log 2-(2*(f:ℝ)/N)*R.card+N*(2*(f:ℝ)/N)^2/2+ε-
      (-2*(f:ℝ)*log 2-(f:ℝ)^2/N) = _
    rw [show (R.card:ℝ) = 2*(f:ℝ)-g by linarith only [sum]]
    field_simp [np.ne']
    ring
  rw [show (2:ℝ)^g = exp ((g:ℝ)*log 2) by rw [exp_natCast_mul,exp_log (by norm_num : (0:ℝ)<2)],
    ← exp_add]
  nth_rw 1 [show (g:ℝ)*log 2+(-(f:ℝ)^2/N+T*g+ε) =
      B-(-2*(f:ℝ)*log 2-(f:ℝ)^2/N) by rw [e]; ring]
  rw [exp_sub B]
  rw [div_mul_div_comm]

#print axioms mix_ratio
end CountGate
end Response.Zigzag.Replica.FibreRepair

