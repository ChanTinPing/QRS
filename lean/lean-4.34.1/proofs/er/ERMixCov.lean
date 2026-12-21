module

public import ERMixMoments
@[expose] public section

/-! Centering the two-colour matrix loses no part of its quadratic
cost after subtracting the bare moment. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical
open Response.ER.Reverse (avg_sub avg_right)
variable {k : ℕ} (G : Chart.Grid k) (hk : 2 ≤ k)

def beta := (k:ℝ) * avg G.joint (fun z => p G z * p G z)

theorem cross (a : Fin k) : avg G.joint (fun z => p G z * P G a z) =
    avg G.joint (fun z => p G z * p G z) := by
  rw [G.avg_pair,G.avg_pair]
  simp only [p,Probe.scale,cal,avg_const]

theorem cov_eq (a b : Fin k) : cov G a b = t G a b - beta G := by
  unfold cov
  simp only [sub_mul,mul_sub,avg_sub,cross,mul_comm (P G a _) (p G _)]
  unfold t beta
  ring

theorem cov_total : 0 ≤ ∑ a, ∑ b, cov G a b := by
  simp only [cov,←mul_sum,←avg_sum,←sum_mul]
  apply mul_nonneg (by positivity)
  apply Probe.nonneg
  intro z
  exact mul_self_nonneg _

include hk in
theorem beta_unit : beta G ∈ Set.Icc (0:ℝ) (1/(k:ℝ)) := by
  refine ⟨mul_nonneg (by positivity) (Probe.nonneg _ fun z => mul_self_nonneg _),?_⟩
  have h : avg G.joint (fun z => p G z * p G z) ≤ avg G.joint (fun z => p G z * (1/(k:ℝ))) :=
    Probe.mono _ fun z => mul_le_mul_of_nonneg_left (p_unit G z).2 (p_unit G z).1
  rw [avg_right] at h
  unfold beta
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)).trans ?_
  rw [←mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (r_unit G hk).2

include hk in
theorem cov_price :
    (∑ a, ∑ b, cov G a b ^ 2) + (k:ℝ)^2 * beta G ^ 2 ≤ ∑ a, ∑ b, t G a b ^ 2 := by
  have e (a b) : t G a b ^ 2 = cov G a b ^ 2 + beta G ^ 2 + 2*beta G * cov G a b := by
    rw [cov_eq]; ring
  simp only [e,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
  nlinarith only [mul_nonneg (beta_unit G hk).1 (cov_total G)]

include hk in
theorem cov_diag (a : Fin k) : t G a a ^ 2 - cov G a a ^ 2 ≤ 2/(k:ℝ) := by
  rw [cov_eq]
  have e := mul_le_of_le_one_left (beta_unit G hk).1 (t_unit G hk a a).2
  rw [show 2/(k:ℝ) = 2*(1/(k:ℝ)) by ring]
  linarith [(beta_unit G hk).2,sq_nonneg (beta G)]

#print axioms cov_price
end Response.ERLower.Mixed
