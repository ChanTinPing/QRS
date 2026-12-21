module

public import ZigzagPosMomBad
@[expose] public section

/-! The forced-label product outside the centering window is
negligible compared with its exact uncut expectation. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
variable {x b k : ℕ} {P : Finset (Block x)} {t : ℝ}

def cost (x b : ℕ) (t : ℝ) := (x:ℝ)*(3*t*(4*b))^2/2

theorem badProd_mean (hb : 2 ≤ b) (hx : b ≤ x) (hk : 0 < k) (p : Shape P b k)
    (small : zcap x b k ≤ 1/2) (tp : 0 < t) (s : topTilt x k b ≤ t) :
    markMean (singleVertexMarkMass (4*b)) (badProd P b k) ≤
      2*exp (cost x b t + 2*k*(topTilt x k b)^2-t*(driftCap x/4))*(1-topTilt x k b)^k := by
  let β := topTilt x k b
  let μ := singleVertexMarkMass (x:=x) (4*b)
  let E := exp (-(k:ℝ)*β-t*(driftCap x/4))
  have bh : 0 < b := by omega
  have nn (a : Fin x → Bool) : 0 ≤ μ a :=
    prod_nonneg fun _ _ => (vertexMarkMass_pos (by positivity : 0 < (4:ℝ)*b) _).le
  have w : markMean μ (badProd P b k) ≤
      E*(markMean μ (tiltExp P b k t)+markMean μ (tiltExp P b k (-t))) := by
    unfold markMean
    rw [← sum_add_distrib,mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [← mul_add,mul_left_comm E]
    exact mul_le_mul_of_nonneg_left (badProd_le hb hx hk p small tp.le a) (nn a)
  have z (u : ℝ) (q : |u| = t) : markMean μ (tiltExp P b k u) ≤ exp (cost x b t) := by
    have a := tiltExp_mean (t:=u) bh p (by rwa [q])
    rw [q] at a
    exact a
  have f := z t (abs_of_pos tp)
  have g := z (-t) (by rw [abs_neg,abs_of_pos tp])
  refine (w.trans (mul_le_mul_of_nonneg_left (add_le_add f g) (exp_pos _).le)).trans ?_
  have bn : 0 ≤ β := tilt_nn ..
  have bs : β ≤ 1/2 := (le_mul_of_one_le_right bn (by linarith [sq_nonneg (b:ℝ)])).trans small
  have r := mul_le_mul_of_nonneg_left (log_lower bn bs) (Nat.cast_nonneg (α:=ℝ) k)
  have one : (1-β)^k = exp (k*log (1-β)) := by rw [exp_natCast_mul,exp_log (by linarith)]
  change E*_ ≤ 2*exp (cost x b t+2*k*β^2-t*(driftCap x/4))*(1-β)^k
  unfold E
  rw [one,← two_mul,mul_left_comm _ 2,mul_assoc 2,← exp_add,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [r])) (by norm_num)

#print axioms badProd_mean
end CountGate

end Response.Zigzag.Replica.FibreRepair
