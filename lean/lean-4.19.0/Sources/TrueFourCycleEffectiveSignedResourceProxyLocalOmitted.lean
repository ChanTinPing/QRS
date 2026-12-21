module

public import TrueFourCycleEffectiveSignedResourceProxyLocalBootstrap
public import TrueFourCycleEffectiveSignedResourceProxyUnclip
@[expose] public section

namespace JSP960.TrueFourCycle
open Set
noncomputable section

theorem effective_proxy_local_omission {r m I J P K : ℝ}
    (hm : 0 < m) (hJ₀ : 0≤J) (hJ : J<1) (hd : 1/2≤1-I-K)
    (hr : |r/m|≤2) :
    |((r+P)/(1-I-K))/(m/(1-J))-r/m|≤2*(|P|/m)+4*(|I-J|+|K|) := by
  have hd₀ : 0<1-I-K := by linarith
  rw [show ((r+P)/(1-I-K))/(m/(1-J))-r/m =
      ((P/m)*(1-J)+(r/m)*((I-J)+K))/(1-I-K) by
    field_simp [hm.ne',hd₀.ne',show 1-J≠0 by linarith]; ring]
  rw [abs_div,abs_of_pos hd₀]
  apply (div_le_iff₀ hd₀).mpr
  have hP : 0≤|P|/m := div_nonneg (abs_nonneg _) hm.le
  have hp : |P/m*(1-J)|≤|P|/m := by
    rw [abs_mul,abs_div,abs_of_pos hm,abs_of_pos (sub_pos.mpr hJ)]
    exact mul_le_of_le_one_right hP (by linarith)
  have hI : |r/m*((I-J)+K)|≤2*(|I-J|+|K|) := by
    rw [abs_mul]
    exact mul_le_mul hr (abs_add_le _ _) (abs_nonneg _) (by norm_num)
  have h := (abs_add_le ((P/m)*(1-J)) ((r/m)*((I-J)+K))).trans (add_le_add hp hI)
  have hQ : 0≤2*(|P|/m)+4*(|I-J|+|K|) := by positivity
  have H := mul_le_mul_of_nonneg_left hd hQ
  linarith

theorem effective_proxy_local_history_rate {M₁ M₂ w z₁ z₂ Z₁ Z₂ X Y ρ D : ℝ}
    (hD : 0<D) (hρ : ρ≤1)
    (hW : |w*(M₁*M₂)|≤4/D)
    (hZ : |Z₂|≤ρ)
    (hz₁ : |z₁|≤X) (hz₂ : |z₂|≤X)
    (hd₁ : |Z₁-z₁|≤Y) (hd₂ : |Z₂-z₂|≤Y) :
    |w*(M₁*M₂)*((1+Z₁)*(1+Z₂)-1)|≤(12/D)*(X+Y) := by
  have hab (a b : ℝ) (h : |a-b|≤Y) (h' : |b|≤X) : |a|≤X+Y := by
    have H := abs_add_le (a-b) b
    rw [sub_add_cancel] at H
    linarith
  have H1 := hab Z₁ z₁ hd₁ hz₁
  have H2 := hab Z₂ z₂ hd₂ hz₂
  have HT : |Z₁*Z₂|≤X+Y := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hZ.trans hρ)).trans H1
  have H : |(1+Z₁)*(1+Z₂)-1|≤3*(X+Y) := by
    rw [show (1+Z₁)*(1+Z₂)-1=Z₁+Z₂+Z₁*Z₂ by ring]
    have H := (abs_add_le (Z₁+Z₂) (Z₁*Z₂)).trans (add_le_add_right (abs_add_le Z₁ Z₂) _)
    linarith
  rw [abs_mul]
  exact (mul_le_mul hW H (abs_nonneg _) (by positivity)).trans_eq (by ring)

#print axioms effective_proxy_local_omission
#print axioms effective_proxy_local_history_rate
end
end JSP960.TrueFourCycle
