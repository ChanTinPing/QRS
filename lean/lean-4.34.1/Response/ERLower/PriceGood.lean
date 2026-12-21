module

public import Response.ERLower.PoissonLow
@[expose] public section

/-! Elementary scalar simplifications of the finite-degree window. -/
open Finset Real Response.ER
open scoped Classical
noncomputable section
namespace Response.ERLower

theorem power_absorbed_exp {L a b : ℝ} (hL : 0≤L) (hb : 0≤b) (m : ℕ)
    (hm : (m:ℝ)*b≤a) :
    (b*L)^m≤exp (a*L) := by
  have h := pow_le_pow_left₀ (mul_nonneg hb hL)
    (show b*L≤exp (b*L) by linarith [add_one_le_exp (b*L)]) m
  rw [← exp_natCast_mul] at h
  exact h.trans (exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hm hL]))

theorem huge_k_real {k : ℕ} (hk : 2≤k) (hL : 10000≤log k) : (10^12:ℝ)≤k := by
  have hK : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have h := power_absorbed_exp (show 0≤log (k:ℝ) by linarith) (by norm_num : (0:ℝ)≤0.25) 4
    (by norm_num : (4:ℕ)*(0.25:ℝ)≤1)
  rw [one_mul,exp_log hK] at h
  exact (show (10^12:ℝ)≤(0.25*log k)^4 from
    (by norm_num : (10^12:ℝ)≤2500^4).trans (pow_le_pow_left₀ (by norm_num)
      (by linarith : (2500:ℝ)≤0.25*log k) 4)).trans h

theorem good_price_numeric {k j : ℕ} (hk : 2≤k) (hL : 10000≤log k)
    (hj : (j:ℝ)≤2.001*(k:ℝ)*log k) :
    goodWindowPrice k j≤0.5*exp (-0.8*log k) := by
  let L := log (k:ℝ)
  have hL' : 10000≤L := hL
  have hL₀ : 0≤L := by linarith
  have hK : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have eK : (k:ℝ)=exp L := (exp_log hK).symm
  have e₁ : (k:ℝ)^3*exp (-7.96*L)=exp (-4.96*L) := by
    rw [eK,← exp_natCast_mul,← exp_add]
    congr 1
    norm_num
    ring
  have e₂ : exp (-0.98*L)*(k:ℝ)*exp (-3.98*L)=exp (-3.96*L) := by
    rw [eK,← exp_add,← exp_add]; congr 1; ring
  have hC : headPrice (exp (-0.98*L)) (exp (-3.98*L)) (exp (-7.96*L)) k≤12*exp (-3.96*L) := by
    unfold headPrice
    have h₁ : exp (-3.98*L)≤exp (-3.96*L) := exp_le_exp.mpr (by linarith)
    have h₂ : exp (-4.96*L)≤exp (-3.96*L) := exp_le_exp.mpr (by linarith)
    nlinarith only [e₁,e₂,h₁,h₂]
  have hFirst :
      (j:ℝ)*headPrice (exp (-0.98*L)) (exp (-3.98*L)) (exp (-7.96*L)) k /
       (exp (-1.05*L)*exp (-1.01*L)) ≤12*(j:ℝ)*exp (-1.90*L) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by positivity)) (by positivity)).trans_eq ?_
    rw [← exp_add,show -1.05*L+-1.01*L = -2.06*L by ring]
    have e : exp (-3.96*L)/exp (-2.06*L)=exp (-1.90*L) := by
      rw [← exp_sub]; congr 1; ring
    calc
      _ = (12*(j:ℝ))*(exp (-3.96*L)/exp (-2.06*L)) := by ring
      _ = _ := by rw [e]
  have hAbs1 : 100*L≤exp (0.1*L) := by
    have h := power_absorbed_exp hL₀ (by norm_num : (0:ℝ)≤0.03) 3
      (by norm_num : (3:ℕ)*(0.03:ℝ)≤0.1)
    have e : (0.03*L)^3 = 0.000027*L^2*L := by ring
    rw [e] at h
    refine le_trans ?_ h
    have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10000) hL' 2
    have h₃ := mul_le_mul_of_nonneg_right h₂ hL₀
    nlinarith only [h₃,hL₀]
  have hF : 12*(j:ℝ)*exp (-1.90*L)≤0.25*exp (-0.8*L) := by
    have H := mul_le_mul_of_nonneg_right hj (show 0≤12*exp (-1.90*L) by positivity)
    have e : 2.001*(k:ℝ)*L*(12*exp (-1.90*L)) = 24.012*L*exp (-0.9*L) := by
      conv_lhs => rw [eK]
      have e' : exp L*exp (-1.90*L)=exp (-0.9*L) := by rw [← exp_add]; congr 1; ring
      rw [← e']
      ring
    change (j:ℝ)*(12*exp (-1.90*L))≤2.001*(k:ℝ)*L*(12*exp (-1.90*L)) at H
    rw [e] at H
    have hh := mul_le_mul_of_nonneg_right hAbs1 (exp_pos (-0.9*L)).le
    rw [← exp_add,show 0.1*L+ -0.9*L = -0.8*L by ring] at hh
    nlinarith only [H,hh,mul_nonneg hL₀ (exp_pos (-0.9*L)).le]
  have hAbs2 : 100*L≤exp (0.9*L) := by
    have h := power_absorbed_exp hL₀ (by norm_num : (0:ℝ)≤0.45) 2
      (by norm_num : (2:ℕ)*(0.45:ℝ)≤0.9)
    refine le_trans ?_ h
    nlinarith only [mul_nonneg (show 0≤L-10000 by linarith) hL₀,hL₀]
  have hSecond : (2/exp (-1.01*L))*(j:ℝ)*(k:ℝ)^4*exp (-exp (0.9*L))≤
      0.25*exp (-0.8*L) := by
    have H := mul_le_mul_of_nonneg_left hj (show 0≤ (2/exp (-1.01*L))*(k:ℝ)^4*exp (-exp (0.9*L)) by positivity)
    have e : (2/exp (-1.01*L))*(k:ℝ)^4*exp (-exp (0.9*L))*(2.001*(k:ℝ)*L) =
        4.002*L*exp (6.01*L-exp (0.9*L)) := by
      rw [eK,← exp_natCast_mul,div_eq_mul_inv,← exp_neg,show -(-1.01*L)=1.01*L by ring]
      have e' : exp (1.01*L)*exp ((4:ℝ)*L)*exp (-exp (0.9*L))*exp L =
          exp (6.01*L-exp (0.9*L)) := by
        rw [← exp_add,← exp_add,← exp_add]; congr 1; ring
      rw [← e']
      push_cast
      ring
    change (2/exp (-1.01*L))*(k:ℝ)^4*exp (-exp (0.9*L))*(j:ℝ)≤_ at H
    rw [e] at H
    have hE : exp (6.01*L-exp (0.9*L))≤exp (-93*L) := exp_le_exp.mpr (by linarith)
    have hM : 16.008*L≤exp (92.2*L) := by linarith [add_one_le_exp (92.2*L)]
    have hM' := mul_le_mul_of_nonneg_right hM (exp_pos (-93*L)).le
    rw [← exp_add,show 92.2*L+ -93*L = -0.8*L by ring] at hM'
    have HH := mul_le_mul_of_nonneg_left hE (show 0≤4.002*L by positivity)
    nlinarith only [H,HH,hM']
  change _+_≤0.5*exp (-0.8*L)
  linarith only [hFirst,hF,hSecond]

end Response.ERLower

#print axioms Response.ERLower.good_price_numeric
