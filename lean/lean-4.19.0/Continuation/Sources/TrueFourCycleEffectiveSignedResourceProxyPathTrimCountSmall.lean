module

public import TrueFourCycleEffectiveSignedResourceProxyPathShortSpokeTrimWord
import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators Classical
noncomputable section

/-- On the short named-length regime it is enough to control the
number of paid occurrences times the common relative port error.
In particular the missing shared-spoke deficit is not in the
denominator of the near-product estimate. -/
theorem effective_proxy_trim_count_budget {k : ℕ} {δ : ℝ}
    (hk : 1≤k) (hδ : 0≤δ) (hSmall : (k:ℝ)*δ≤1/2) :
    (1+δ)^k≤2 ∧ 2*(k:ℝ)*δ*(1+δ)+2*δ≤5*(k:ℝ)*δ := by
  have hk' : (1:ℝ)≤k := by exact_mod_cast hk
  have hd : δ≤(k:ℝ)*δ := by simpa using mul_le_mul_of_nonneg_right hk' hδ
  have hδ' : δ≤1/2 := hd.trans hSmall
  have he : Real.exp (1/2:ℝ)≤2 := by
    have H : (Real.exp (1/2:ℝ))^2=Real.exp 1 := by
      rw [sq,←Real.exp_add,show (1/2:ℝ)+1/2=1 by norm_num]
    nlinarith [Real.exp_one_lt_three,Real.exp_pos (1/2:ℝ)]
  constructor
  · calc
      _ ≤ (Real.exp δ)^k := pow_le_pow_left₀ (by positivity) (by
        simpa only [add_comm] using Real.add_one_le_exp δ) _
      _ = Real.exp ((k:ℝ)*δ) := by rw [Real.exp_natCast_mul]
      _ ≤ _ := (Real.exp_le_exp.mpr hSmall).trans he
  · have H := mul_le_mul_of_nonneg_left hδ' (show 0≤2*(k:ℝ)*δ by positivity)
    nlinarith only [H,hd]

theorem effective_proxy_short_spoke_trim_word_linear {p q : ℕ}
    (a b : (((Fin p⊕Fin q)×Bool)⊕Fin 5)→ℝ)
    {δ x y x' y' : ℝ} (hδ : 0≤δ) (hSmall : ((2*(p+q)+5:ℕ):ℝ)*δ≤1/2)
    (ha : ∀ i,0≤a i) (hb : ∀ i,0≤b i) (h : ∀ i,|a i-b i|≤δ*b i)
    (hx : 0≤x) (hx' : 0≤x') (hy' : 0≤y') (hy₁ : y'≤1) (hyU : y≤1)
    (hX : |x'-x|≤δ*x) (hY : |y'-y|≤δ*y) :
    |(∏ i,a i)*(x'*(1-y'))-(∏ i,b i)*(x*(1-y))|≤
      5*((2*(p+q)+5:ℕ):ℝ)*δ*x*(∏ i,b i) := by
  obtain ⟨h2,h5⟩:=effective_proxy_trim_count_budget (by omega) hδ hSmall
  refine (effective_proxy_short_spoke_trim_word a b hδ h2 ha hb h hx hx' hy' hy₁ hyU hX hY).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5 hx) (prod_nonneg (fun i _=>hb i))

#print axioms effective_proxy_short_spoke_trim_word_linear
end
end JSP960.TrueFourCycle
