module

public import Response.Regular.ExpansionBound
public import Response.Regular.ScaleData
public import Mathlib.Tactic.FieldSimp
@[expose] public section

open Finset Real Filter Topology Response.ER.Warning
noncomputable section
namespace Response.Regular

theorem support_inputs {k n : ℕ} {p : ℝ} (hk : 6 ≤ (k:ℝ))
    (i : p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)))
    (data : ScaleData (Fin k) n p) :
    0 ≤ p ∧ 0 ≤ 1-k*p ∧ 0 ≤ 1-2*p ∧ 0 < Z p k (n+1) ∧
    1-k*p+p ≤ (1-2*p)*(6/k) ∧ (1-2*p)^(n+1)/Z p k (n+1) ≤ 8/(k:ℝ)^3 := by
  simp only [ScaleData,Fintype.card_fin] at data
  obtain ⟨_,_,z,l⟩ := data
  have kp : 0 < (k:ℝ) := by linarith only [hk]
  have km : 0 < (k:ℝ)-1 := by linarith only [hk]
  obtain ⟨lo,hi⟩ := i
  unfold endpoint at lo hi
  rw [div_le_iff₀ kp] at lo
  rw [le_div_iff₀ kp] at hi
  have hi' : k*p ≤ 1 := by linarith only [hi,show 0 ≤ 2/5/((k:ℝ)-1) by positivity]
  have lo' : (k:ℝ)*(1-k*p) ≤ 2 := by
    have b : (k:ℝ)*(3/5/((k:ℝ)-1)) ≤ 2 := by field_simp; linarith only [hk]
    linarith only [mul_le_mul_of_nonneg_left lo kp.le,b]
  have pm : 0 ≤ p := by
    by_contra! neg
    linarith only [hk,lo',mul_neg_of_pos_of_neg (pow_pos kp 2) neg]
  have sm : p ≤ 1/6 := by nlinarith only [pm,hk,hi']
  have q : 0 ≤ 1-2*p := by linarith only [sm]
  have zp : 0 < Z p k (n+1) := pos_of_mul_pos_right (by linarith only [z] :
    0 < k * Z p k (n+1)) kp.le
  refine ⟨pm,by linarith only [hi'],q,zp,?_,?_⟩
  · field_simp
    linarith only [lo',hi',sm]
  · have cap : (1-2*p)^(n+1) ≤ ((1-p)^(n+1))^2 := by
      rw [← pow_mul,Nat.mul_comm,pow_mul]
      exact pow_le_pow_left₀ q (by nlinarith only [sq_nonneg p]) _
    have b := pow_le_pow_left₀ (show 0 ≤ (k:ℝ)^2*(1-p)^(n+1) by
      exact mul_nonneg (by positivity) (pow_nonneg (by linarith only [sm]) _)) l 2
    have y : (k:ℝ)^4 * (1-2*p)^(n+1) ≤ 8*(k*Z p k (n+1)) := by
      linarith only [mul_le_mul_of_nonneg_left cap (show 0 ≤ (k:ℝ)^4 by positivity),b,z]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ zp).mpr
    exact le_of_mul_le_mul_left (by linarith only [y]) kp

end Response.Regular
