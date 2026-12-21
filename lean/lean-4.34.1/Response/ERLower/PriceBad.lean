module

public import Response.ERLower.PriceGood
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section

/-! Elementary scalar cost for a rare high bare-prior sum. -/
open Finset Real Response.ER
open scoped Classical
noncomputable section
namespace Response.ERLower

theorem floor_price_upper {k : ℕ} (hk : 2≤k) : floorPrice k ≤ exp (4/(k:ℝ)) := by
  let x : ℝ := k
  let α := 1-1/x
  have hx : 0<x := by change (0:ℝ)<(k:ℝ); exact_mod_cast (show 0<k by omega)
  have hK : (2:ℝ)≤x := by change (2:ℝ)≤(k:ℝ); exact_mod_cast hk
  have hα : 0<α := reciprocal_floor hk
  have h₁ := one_sub_inv_le_log_of_pos hα
  have hE : 1-α⁻¹ = -(1/(x-1)) := by
    have hx₁ : x-1≠0 := by linarith
    unfold α
    field_simp
    ring
  rw [hE] at h₁
  have h₂ : 2/(x-1)≤4/x := (div_le_div_iff₀ (by linarith) hx).mpr (by linarith)
  have hE' : floorPrice k = exp ((-2:ℝ)*log α) := by
    unfold floorPrice
    change α⁻¹ ^ 2 = _
    rw [show (-2:ℝ)*log α = -((2:ℕ)*log α) by push_cast; ring, exp_neg,exp_natCast_mul,exp_log hα,inv_pow]
  rw [hE']
  refine exp_le_exp.mpr ?_
  rw [show 2/(x-1)=2*(1/(x-1)) by ring] at h₂
  linarith only [h₁,h₂]

theorem bad_price_numeric {k j : ℕ} (hk : 2≤k) (hL : 10000≤log k)
    (hj : (j:ℝ)≤2.001*(k:ℝ)*log k)
    {m : ℝ} (hm₀ : 0≤m) (hm : m≤1/((k:ℝ)-1)) :
    badWindowPrice k j m≤0.25*exp (-0.8*log k) := by
  let x : ℝ := k
  let L := log x
  have hkHuge : 10^12≤x := huge_k_real hk hL
  have hx : 0<x := by linarith
  have hL' : 10000≤L := hL
  have hL₀ : 0≤L := by linarith
  have hE : x=exp L := (exp_log hx).symm
  have h₁ : 2.001*L≤x := by
    have hh := power_absorbed_exp hL₀ (by norm_num : (0:ℝ)≤0.5) 2 (by norm_num : (2:ℕ)*(0.5:ℝ)≤1)
    rw [one_mul,← hE] at hh
    nlinarith only [hh,mul_nonneg (show 0≤L-10000 by linarith) hL₀,hL₀]
  have hj' : (j:ℝ)≤x^2 := hj.trans (by
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hx.le])
  have hPoly : 32*x*(j:ℝ)^2≤exp (6*L) := by
    have h := pow_le_pow_left₀ (show (0:ℝ)≤j by positivity) hj' 2
    have h' := mul_le_mul_of_nonneg_left h (show 0≤32*x by positivity)
    have h32 : 32≤x := by linarith
    have h'' := mul_le_mul_of_nonneg_right h32 (show 0≤x^5 by positivity)
    rw [show 6*L=(6:ℕ)*L by push_cast; ring,exp_natCast_mul,← hE]
    nlinarith only [h',h'']
  have hfloor := pow_le_pow_left₀ (floorPrice_nn k) (floor_price_upper hk) j
  rw [← exp_natCast_mul] at hfloor
  have hF : (floorPrice k)^j≤exp (8.004*L) := by
    refine hfloor.trans (exp_le_exp.mpr ?_)
    have H := mul_le_mul_of_nonneg_right hj (show 0≤4/x by positivity)
    have e : 2.001*x*L*(4/x)=8.004*L := by field_simp; ring
    change (j:ℝ)*(4/x) ≤ 2.001*x*L*(4/x) at H
    rw [e] at H
    exact H
  have hM : ((j:ℝ)-1)*(exp 1-1)*m≤5*L := by
    have hE₀ : 0≤exp 1-1 := sub_nonneg.mpr (one_le_exp_iff.mpr (by norm_num))
    have hE₁ : exp 1-1≤2 := by linarith [exp_one_lt_three]
    have hT : (exp 1-1)*m≤2*(1/(x-1)) :=
      mul_le_mul hE₁ hm hm₀ (by norm_num)
    have hJ : ((j:ℝ)-1)*(exp 1-1)*m≤(j:ℝ)*((exp 1-1)*m) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hE₀ hm₀)
    have hcoef : 2.001*x*(2*(1/(x-1)))≤5 := by
      rw [show 2.001*x*(2*(1/(x-1)))=(4.002*x)/(x-1) by ring]
      exact (div_le_iff₀ (by linarith)).mpr (by linarith)
    calc
      _ ≤ _ := hJ
      _ ≤ 2.001*x*L*(2*(1/(x-1))) := mul_le_mul hj hT (mul_nonneg hE₀ hm₀) (by positivity)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hcoef hL₀
        nlinarith only [h]
  have hT : exp (1-0.001*x*L+((j:ℝ)-1)*(exp 1-1)*m)≤
      exp (1-0.001*x*L+5*L) := exp_le_exp.mpr (by linarith)
  unfold badWindowPrice
  change 32*x*(j:ℝ)^2*(floorPrice k)^j*exp (1-0.001*x*L+((j:ℝ)-1)*(exp 1-1)*m) ≤ _
  refine (mul_le_mul (mul_le_mul hPoly hF (pow_nonneg (floorPrice_nn k) _) (exp_pos _).le)
    hT (exp_pos _).le (by positivity)).trans ?_
  rw [← exp_add,← exp_add]
  have hf : exp (6*L+8.004*L+(1-0.001*x*L+5*L))≤exp (-2*L) := by
    have h := mul_le_mul_of_nonneg_right (show 1000000000≤0.001*x by linarith) hL₀
    exact exp_le_exp.mpr (by linarith only [h,hL'])
  refine hf.trans ?_
  have hh : 4≤exp (1.2*L) := by linarith [add_one_le_exp (1.2*L)]
  have hz := mul_le_mul_of_nonneg_left hh (exp_pos (-2*L)).le
  rw [← exp_add,show -2*L+1.2*L = -0.8*L by ring] at hz
  linarith only [hz]

end Response.ERLower

#print axioms Response.ERLower.bad_price_numeric
