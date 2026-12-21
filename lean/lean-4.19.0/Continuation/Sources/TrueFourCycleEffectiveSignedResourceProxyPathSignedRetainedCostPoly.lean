module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedCostScalar
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical BigOperators
noncomputable section

/-- Numerical positive costs in a common variable (Zge 1). The long
repeat estimate keeps the last return payment and grows as (Z^8) per
length, whereas the dormant signed head has a fixed maximal degree. -/
theorem effective_proxy_signed_retained_cost_poly {Z U D S : ℝ}
    (hZ : 1≤Z) (hU : 0≤U) (hUZ : U≤Z) (hD : 1≤D)
    (hS : 0≤S) (W s L : ℕ) (hL : (L:ℝ)+1≤S*Z^2) :
    ((if L<W then 2*(2*(L:ℝ)+1)*U^L+8 else 0) ≤ (4*(W:ℝ)+10)*Z^W) ∧
    ((((L+1:ℕ):ℝ)*(2*(U+U+U*U))+(L:ℝ)*(2*min U U)+4*D⁻¹)*
    ((L:ℝ)+1)^2*(4*(1+(s:ℝ)*10^s))
      ≤ ((8*S+4)*S^2*(4*(1+(s:ℝ)*10^s)))*Z^8) := by
  have hz : 0≤Z := zero_le_one.trans hZ
  have hZp (m : ℕ) : 1≤Z^m := one_le_pow₀ hZ
  constructor
  · split
    next h =>
      have hLw : (L:ℝ)≤W := by exact_mod_cast h.le
      have hp : U^L≤Z^W :=
        (pow_le_pow_left₀ hU hUZ _).trans (pow_le_pow_right₀ hZ h.le)
      have hJ : 2*(2*(L:ℝ)+1)*U^L≤2*(2*(W:ℝ)+1)*Z^W := by
        apply mul_le_mul _ hp (pow_nonneg hU _) (by positivity)
        linarith
      nlinarith only [hJ,hZp W]
    next _ => positivity
  · push_cast
    rw [min_self]
    have hi : D⁻¹≤1 := inv_le_one_of_one_le₀ hD
    have hMin : 0≤S*Z^2 := mul_nonneg hS (sq_nonneg Z)
    have hG : 2*(U+U+U*U)+2*U≤8*Z^2 := by
      have hu2 := pow_le_pow_left₀ hU hUZ 2
      nlinarith only [hZ,hUZ,hu2,hZp 1, mul_nonneg hz (sub_nonneg.mpr hZ)]
    have hLH : (L:ℝ)+1≥0 := by positivity
    have hh : ((L:ℝ)+1)*(2*(U+U+U*U))+(L:ℝ)*(2*U)+4*D⁻¹≤(8*S+4)*Z^4 := by
      calc
        _ ≤ ((L:ℝ)+1)*(2*(U+U+U*U)+2*U)+4 := by nlinarith only [hi,hU]
        _ ≤ (S*Z^2)*(8*Z^2)+4 :=
          add_le_add_right (mul_le_mul hL hG (by positivity) hMin) _
        _ ≤ _ := by nlinarith only [hZp 4]
    have hp := pow_le_pow_left₀ hLH hL 2
    have hProd := mul_le_mul hh hp (sq_nonneg _) (by positivity : 0≤(8*S+4)*Z^4)
    exact (mul_le_mul_of_nonneg_right hProd (by positivity : 0≤4*(1+(s:ℝ)*10^s))).trans_eq
      (by ring)

#print axioms effective_proxy_signed_retained_cost_poly
end
end JSP960.TrueFourCycle
