module

public import CriticalQueryReferenceVetoStability
public import Mathlib.Data.Nat.Choose.Bounds
@[expose] public section

namespace JSP960.CriticalQuery.Reference

theorem er_veto_sparse_scalars (r K : ℕ) (q C : ℝ)
    (hR : 0<r) (hq : 0≤q) (hq' : q≤1) (hQ : q^3≤1/2)
    (hC : (r:ℝ)*q≤C) :
    let p := (1-q^3)^r.choose 3
    let E := (r.choose 3:ℝ)*(3*(r:ℝ))*(q^5+q^6)
    let d := ((K:ℝ)*(r.choose 2:ℝ))*q^3
    Real.exp (-(C^3)/3)≤p ∧ E≤C^5/(r:ℝ) ∧ d≤C^3*(K:ℝ)/(2*(r:ℝ)) := by
  let R : ℝ := r
  have hR' : 0<R := by unfold R; exact_mod_cast hR
  have hm2 := Nat.choose_le_pow_div (α:=ℝ) 2 r
  have hm3 := Nat.choose_le_pow_div (α:=ℝ) 3 r
  norm_num at hm2 hm3
  have hC' (k : ℕ) : R^k*q^k≤C^k := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) hC k
  have hC2 : (r.choose 3:ℝ)*q^3≤C^3/6 := by
    have H := mul_le_mul_of_nonneg_right hm3 (pow_nonneg hq 3)
    nlinarith only [H,hC' 3]
  have hExp : Real.exp (-(C^3)/3)≤(1-q^3)^r.choose 3 :=
    (Real.exp_le_exp.mpr (by linarith only [hC2])).trans
      (positive_veto_product_lb (q^3) (pow_nonneg hq 3) hQ (r.choose 3))
  have hR₀ : 0≤R := hR'.le
  have hE : (r.choose 3:ℝ)*(3*R)*(q^5+q^6)≤R^4*q^5 := by
    have hQ' : q^5+q^6≤2*q^5 := by
      have H := mul_le_mul_of_nonneg_left hq' (pow_nonneg hq 5)
      nlinarith only [H]
    calc
      _ ≤ (R^3/6)*(3*R)*(2*q^5) := mul_le_mul
        (mul_le_mul_of_nonneg_right hm3 (by positivity)) hQ' (by positivity) (by positivity)
      _ = _ := by ring
  have hEr : R^4*q^5≤C^5/R := by
    apply (le_div_iff₀ hR').mpr
    nlinarith only [hC' 5]
  have hD : ((K:ℝ)*(r.choose 2:ℝ))*q^3≤C^3*(K:ℝ)/(2*R) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm2 (Nat.cast_nonneg K))
      (show 0≤q^3*(2*R) by positivity)
    have H' := mul_le_mul_of_nonneg_right (hC' 3) (Nat.cast_nonneg K : (0:ℝ)≤K)
    nlinarith only [H,H']
  exact ⟨hExp,hE.trans hEr,hD⟩

end JSP960.CriticalQuery.Reference
