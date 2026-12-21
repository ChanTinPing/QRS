module

public import BookPrivateCavityBFLOuterStep
public import BookPrivateCavityBFLForwardGenericNumeric
public import BookPrivateCavityBFLForwardNoiseFinal
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Real Asymptotics JSP960.RemovalTerminalLaw
open scoped Topology BigOperators

theorem outer_bernoulli {a : ℝ} (_ha : 0≤a) (ha1 : a≤1) (k : ℕ) :
    1-(k:ℝ)*a ≤ (1-a)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr ha1)
    refine le_trans ?_ h
    nlinarith only [mul_nonneg (Nat.cast_nonneg k : 0≤(k:ℝ)) (sq_nonneg a)]

theorem outer_ratio_lower {m₀ : ℝ} (k i n : ℕ) (hi : i<n)
    (hm : 3<m₀-3*(n:ℝ)) (hlarge : 6*(k:ℝ)≤m₀-3*(n:ℝ)) :
    (((m₀-3*(i:ℝ))/m₀)^k)/2≤((m₀-3*(i+1:ℝ))/m₀)^k := by
  have hi' : (i:ℝ)≤n := by exact_mod_cast hi.le
  have hm₀ : 0<m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  let m := m₀-3*(i:ℝ)
  have hm3 : 3<m := by dsimp [m]; linarith only [hi',hm]
  have hm6 : 6*(k:ℝ)≤m := by dsimp [m]; linarith only [hi',hlarge]
  have hm' : 0<m := by linarith
  have hratio : (m₀-3*(i+1:ℝ))/m₀ = (m/m₀)*(1-3/m) := by
    field_simp
    dsimp [m]
    ring
  rw [hratio,mul_pow]
  have h := outer_bernoulli (a:=3/m) (by positivity) ((div_le_one hm').mpr hm3.le) k
  have hh : (k:ℝ)*(3/m)≤1/2 := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hm').mpr
    convert mul_le_mul_of_nonneg_right hm6 (show 0≤(1:ℝ)/2 by norm_num) using 1
    all_goals ring
  have hhalf : (1/2:ℝ)≤(1-3/m)^k := by linarith only [h,hh]
  have hmul := mul_le_mul_of_nonneg_left hhalf (show 0≤(m/m₀)^k by positivity)
  simpa only [mul_one_div, mul_one] using hmul

theorem outer_exponent_scale {M k h : ℕ} (hM : 3≤M)
    (he : 2*M+(M-2)*k≤2*M*h) {x p : ℝ} (hx : 1≤x)
    (hp : x^(-(1/2:ℝ)+1/(M:ℝ))≤p) :
    x≤x^h*p^k := by
  have hx0 : 0<x := by linarith
  have hm : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hMc : 2≤M := by omega
  have he' : 2*(M:ℝ)+(M-2)*k≤2*(M:ℝ)*h := by exact_mod_cast he
  have hh : (1:ℝ)≤(h:ℝ)+(-(1/2:ℝ)+1/(M:ℝ))*k := by
    have H : 2*(M:ℝ)*1 ≤ 2*(M:ℝ)*((h:ℝ)+(-(1/2:ℝ)+1/(M:ℝ))*k) := by
      have H' : 2*(M:ℝ)*((h:ℝ)+(-(1/2:ℝ)+1/(M:ℝ))*k) =
          2*(M:ℝ)*h-(M-2)*k := by field_simp; ring
      rw [H']
      linarith only [he']
    exact le_of_mul_le_mul_left H (show 0<2*(M:ℝ) by positivity)
  calc
    x = x^(1:ℝ) := by rw [Real.rpow_one]
    _ ≤ x^((h:ℝ)+(-(1/2:ℝ)+1/(M:ℝ))*(k:ℝ)) := Real.rpow_le_rpow_of_exponent_le hx hh
    _ = x^h*(x^(-(1/2:ℝ)+1/(M:ℝ)))^k := by
      rw [Real.rpow_add hx0, Real.rpow_mul hx0.le, Real.rpow_natCast,Real.rpow_natCast]
    _ ≤ x^h*p^k := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _) hp k) (by positivity)

end JSP960.BookPrivateCavity

