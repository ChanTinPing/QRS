module

public import ZigzagHighGraphPairWindow
public import ZigzagPlacementEdges
@[expose] public section

/-! Integrate the actual graph envelope over the independent marks
and put it in the normalization of XI (5). -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

def highPairGraphAverage {x k b : ℕ} (P Q : Finset (Block x)) (T : ℝ) : ℝ :=
  markMean (vertexMarkProductMass (4*b)) (fun a => highPairGraphMass (k:=k) (b:=b) P Q T a)

def highGraphSingleBenchmark (x k b f : ℕ) : ℝ :=
  (1/2:ℝ)^f*exp (-(f:ℝ)^2/(2*((ER.pairs x).card:ℝ)))*(1-topTilt x k b)^k

theorem highPairGraphAverage_le {x b k : ℕ} (hb : 0 < b) (P Q : Finset (Block x)) (T B : ℝ)
    (h : ∀ a, highPairGraphMass (k:=k) (b:=b) P Q T a ≤
      exp (B+highMarkedExponent (topBlocks P b ∪ topBlocks Q b) k b a)) :
    highPairGraphAverage (k:=k) (b:=b) P Q T ≤ exp B*highMarkedMass (topBlocks P b ∪ topBlocks Q b) k b := by
  unfold highPairGraphAverage highMarkedMass markMean
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  have E : 0 ≤ vertexMarkProductMass (4*b) a := prod_nonneg fun _ _ => (pairMarkMass_pos (by positivity : 0 < (4:ℝ)*b) _).le
  exact (mul_le_mul_of_nonneg_left (h a) E).trans_eq (by rw [exp_add]; ring)

set_option maxHeartbeats 800000 in
theorem highPairGraph_ratio {x k b f : ℕ} (hb : 0 < b) (P Q : Finset (Block x))
    (p : (internal P).card = f) (q : (internal Q).card = f) (hp : 0 < (ER.pairs x).card)
    (ε : ℝ)
    (h : ∀ a,
      let R := internal P ∪ internal Q
      let T := 2*(f:ℝ)/(ER.pairs x).card
      highPairGraphMass (k:=k) (b:=b) P Q T a ≤
        exp (-(R.card:ℝ)*log 2 - T*R.card+((ER.pairs x).card:ℝ)*T^2/2+
          highMarkedExponent (topBlocks P b ∪ topBlocks Q b) k b a+ε)) :
    let g := (internal P ∩ internal Q).card
    let T := 2*(f:ℝ)/(ER.pairs x).card
    highPairGraphAverage (k:=k) (b:=b) P Q T/(highGraphSingleBenchmark x k b f)^2 ≤
      (2:ℝ)^g*exp (-(f:ℝ)^2/(ER.pairs x).card+T*g+ε)*highPairMarkRatio (topBlocks P b ∪ topBlocks Q b) k b := by
  intro g T
  let R := internal P ∪ internal Q
  let N := ((ER.pairs x).card:ℝ)
  let B := -(R.card:ℝ)*log 2-T*R.card+N*T^2/2+ε
  let A := topBlocks P b ∪ topBlocks Q b
  have np : 0 < N := by unfold N; exact_mod_cast hp
  have sum : (R.card:ℝ)+g = 2*(f:ℝ) := by
    have e := card_union_add_card_inter (internal P) (internal Q)
    rw [p,q] at e
    unfold g R
    exact_mod_cast (by omega : (internal P ∪ internal Q).card+(internal P ∩ internal Q).card = 2*f)
  have m := highPairGraphAverage_le (k:=k) (b:=b) hb P Q T B (fun a => by
    have h' := h a
    change highPairGraphMass (k:=k) (b:=b) P Q T a ≤ exp (_+highMarkedExponent A k b a+ε) at h'
    exact h'.trans_eq (by unfold B; congr 1; ring))
  refine (div_le_div_of_nonneg_right m (sq_nonneg _)).trans_eq ?_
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

end Response.Zigzag.Replica.FibreRepair
