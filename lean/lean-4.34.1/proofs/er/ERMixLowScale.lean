module

public import ERMixStarGrowth
public import Response.ER.Monotone
@[expose] public section

/-! Numerical consequences of the scalar comparison window. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} {d : ℝ} (G : Chart.Grid k)
open Real

structure Scale (k : ℕ) (d : ℝ) : Prop where
  hk : 2 ≤ k
  hL : 10000 ≤ log k
  hd : d ∈ Set.Icc (ER.left k) (ER.right k)
  pos : 0 < d
  lo : 2*(k:ℝ)*log k-2*log k ≤ d
  hi : d ≤ 2*(k:ℝ)*log k
  min : 1.99999*(k:ℝ)*log k ≤ d
  kp : 0 < (k:ℝ)
  huge : (10^12:ℝ) ≤ k
  exp : 10^8*(log k)^2 ≤ Real.exp (0.05*log k)

theorem scale (hk : 2 ≤ k) (hL : 10000 ≤ log k)
    (hd : d ∈ Set.Icc (ER.left k) (ER.right k)) : Scale k d := by
  have L : 0 ≤ log k := by linarith
  have huge := huge_k_real hk hL
  have low := hd.1
  have high := hd.2
  unfold ER.left at low
  unfold ER.right at high
  have kp : 0 < (k:ℝ) := by linarith
  have lo : 2*(k:ℝ)*log k-2*log k ≤ d := by linarith
  have dm : 1.99999*(k:ℝ)*log k ≤ d := by nlinarith [mul_le_mul_of_nonneg_right huge L]
  have dp : 0 < d := lt_of_lt_of_le
    (mul_pos (mul_pos (by norm_num) kp) (by linarith)) dm
  refine ⟨hk,hL,hd,dp,lo,by linarith,dm,kp,huge,?_⟩
  have e := power_absorbed_exp L (by norm_num : (0:ℝ) ≤ 0.005) 10
    (by norm_num : (10:ℝ)*0.005 ≤ 0.05)
  refine le_trans ?_ e
  have m := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10000) hL 8
  nlinarith only [mul_le_mul_of_nonneg_right m (sq_nonneg (log k)),sq_nonneg (log k)]

namespace Scale
variable (h : Scale k d)
include h

theorem Lpos : 0 < log k := by linarith [h.hL]
theorem exp_log : Real.exp (log k) = k := Real.exp_log h.kp
theorem strong : 10^8 * (log k)^2 ≤ (k:ℝ) :=
  h.exp.trans ((Real.exp_le_exp.mpr (by linarith [h.hL] : 0.05*log k ≤ log k)).trans_eq h.exp_log)

theorem r_min (hw : avg G.u G.bare ≤ 1/((k:ℝ)-1)) : 0.999999 ≤ r G := by
  rw [r_eq G h.hk]
  have m : 1/((k:ℝ)-1) ≤ 0.000001 :=
    (div_le_iff₀ (by linarith [h.huge])).mpr (by linarith [h.huge])
  linarith

end Scale
#print axioms scale
end Response.ERLower.Mixed
