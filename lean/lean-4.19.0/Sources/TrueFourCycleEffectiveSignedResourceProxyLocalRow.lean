module

public import TrueFourCycleEffectiveSignedResourceProxyProduct
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

theorem effective_proxy_local_face {a b c z₀ z₁ z₂ ρ X Y : ℝ}
    (hρ : 0≤ρ) (hr : ρ≤1)
    (hb : |b|≤ρ) (hc : |c|≤ρ)
    (h0 : |a-z₀|≤Y) (h1 : |b-z₁|≤Y) (h2 : |c-z₂|≤Y)
    (hz0 : |z₀|≤X) (hz1 : |z₁|≤X) (hz2 : |z₂|≤X) :
    |(1+a)*(1+b)*(1+c)-(1+z₀)|≤(2+9*ρ)*X+(3+9*ρ)*Y := by
  have hab (x z : ℝ) (h : |x-z|≤Y) (g : |z|≤X) : |x|≤X+Y := by
    have H := abs_add_le (x-z) z
    rw [sub_add_cancel] at H
    linarith
  have Hρ := effective_proxy_three_product_l1 hρ hr hb hc (a:=a)
  have hlin : |a+b+c-z₀|≤2*X+3*Y := by
    rw [show a+b+c-z₀=(a-z₀)+b+c by ring]
    have H := (abs_add_le ((a-z₀)+b) c).trans (add_le_add_right (abs_add_le (a-z₀) b) _)
    have hb' := hab b z₁ h1 hz1
    have hc' := hab c z₂ h2 hz2
    linarith
  rw [show (1+a)*(1+b)*(1+c)-(1+z₀)=
      ((1+a)*(1+b)*(1+c)-1-(a+b+c))+(a+b+c-z₀) by ring]
  refine (abs_add_le _ _).trans (add_le_add Hρ hlin |>.trans ?_)
  have H := mul_le_mul_of_nonneg_left
    (show |a|+|b|+|c|≤3*(X+Y) by linarith [hab a z₀ h0 hz0, hab b z₁ h1 hz1,hab c z₂ h2 hz2])
    (show 0≤3*ρ by positivity)
  nlinarith only [H]

/-- Local nonlinear absolute row budget; keeping near-unit mass is
needed for the e^{3u} sup bootstrap, unlike the weaker L1 row cap. -/
theorem effective_proxy_local_row {T : Type*} (S : Finset T)
    (w a b c z₁ z₂ : T→ℝ) (z₀ ρ X Y : ℝ)
    (hρ : 0≤ρ) (hr : ρ≤1/100) (hX : 0≤X) (hY : 0≤Y)
    (hw : ∀ q∈S,0≤w q) (hM : (∑ q∈S,w q)≤21/20)
    (hb : ∀ q∈S,|b q|≤ρ) (hc : ∀ q∈S,|c q|≤ρ)
    (h0 : ∀ q∈S,|a q-z₀|≤Y) (h1 : ∀ q∈S,|b q-z₁ q|≤Y)
    (h2 : ∀ q∈S,|c q-z₂ q|≤Y) (hz₀ : |z₀|≤X)
    (hz₁ : ∀ q∈S,|z₁ q|≤X) (hz₂ : ∀ q∈S,|z₂ q|≤X) :
    |∑ q∈S,w q*((1+a q)*(1+b q)*(1+c q)-(1+z₀))|≤(5/2)*X+4*Y := by
  let B := (2+9*ρ)*X+(3+9*ρ)*Y
  have hB : 0≤B := by unfold B; positivity
  have hcap (q : T) (hq : q∈S) :
      |w q*((1+a q)*(1+b q)*(1+c q)-(1+z₀))|≤w q*B := by
    rw [abs_mul,abs_of_nonneg (hw q hq)]
    exact mul_le_mul_of_nonneg_left (effective_proxy_local_face hρ (by linarith)
      (hb q hq) (hc q hq) (h0 q hq) (h1 q hq) (h2 q hq) hz₀ (hz₁ q hq) (hz₂ q hq)) (hw q hq)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum hcap).trans ?_)
  rw [←Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right hM hB).trans ?_
  unfold B
  have h1 := mul_le_mul_of_nonneg_right (show ρ≤1/100 from hr) hX
  have h2 := mul_le_mul_of_nonneg_right (show ρ≤1/100 from hr) hY
  nlinarith only [h1,h2,hX,hY]

#print axioms effective_proxy_local_row
end
end JSP960.TrueFourCycle
