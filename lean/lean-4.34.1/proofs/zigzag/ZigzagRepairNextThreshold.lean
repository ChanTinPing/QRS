module

public import ZigzagRepairNextFraction
public import ZigzagRepairNextThermal
@[expose] public section

/-! At power 1+1/√S, the leading quadratic penalty cancels the S/2
part of the threshold, leaving a bounded term in the log. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness
open Filter
open scoped Topology
variable {x f : ℕ} {V : Block n} {P : Finset (Block n)} {θ β H v : ℝ}


theorem clip_power {S u E A t Z W : ℝ} (v0 : 0 ≤ 1+u) (v1 : 1+u ≤ 2)
    (eq : u^2*S = 1) (en : 0 ≤ E)
    (base : |Z - (-A + t + 1/2*S)| ≤ E)
    (next : |W - (-A + (1+u)*t + (1+u)^2/2*S)| ≤ E) :
    W - (1+u)*Z - u*(S/2 + H + A) ≤ 1+3*E-u*H := by
  have l := mul_le_mul_of_nonneg_left (abs_le.mp base).1 v0
  have r := (abs_le.mp next).2
  linarith only [l,r,eq,mul_le_mul_of_nonneg_right v1 en]

theorem fraction_first {u ε : ℝ} (h : OnResidue P V x b k f) (up : 0 ≤ u) (u1 : u ≤ 1)
    (power : u^2*topPoissonMean x k b = 1)
    (first : thermal P V x b k f 1) (boost : thermal P V x b k f (1+u))
    (small : exp (1+3*bandError b - u*H) ≤ ε) :
    let β := topTilt x k b
    let θ := lowSingleField x k b f 1
    1-ε ≤ finiteMean (clipped P V b θ β
      (Replica.Profile.screen P V b θ β (topPoissonMean x k b/2+H))) := by
  intro β θ
  let S := topPoissonMean x k b
  let A := (f:ℝ)*log 2
  have eq : exp (S/2+H+A) = exp (S/2+H) * 2^(internal P).card := by
    rw [exp_add,h.edges]
    unfold A
    rw [exp_natCast_mul,exp_log (by norm_num : (0:ℝ)<2)]
  have u' := patch_fractional P V b θ β (S/2+H+A) u up
  dsimp only at u'
  rw [eq] at u'
  apply sub_le_comm.mp
  refine u'.trans ((exp_le_exp.mpr ?_).trans small)
  unfold thermal at first boost
  dsimp only at first boost
  rw [one_mul,one_mul,one_mul,one_pow,neg_mul] at first
  rw [neg_mul] at boost
  exact clip_power (by linarith : 0 ≤ 1+u) (by linarith) power
    (by unfold bandError; positivity : 0 ≤ bandError b) first boost

#print axioms fraction_first
end Witness

end Response.Zigzag.Replica.FibreRepair
