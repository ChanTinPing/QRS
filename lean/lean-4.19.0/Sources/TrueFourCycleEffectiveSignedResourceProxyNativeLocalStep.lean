module

public import TrueFourCycleEffectiveSignedResourceProxySourceUnits
public import TrueFourCycleEffectiveSignedResourceProxyLocalBox
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

/-- One literal root row in the stopped native box. The full signed
roster is not an input here; the source absolute sum is for this row. -/
theorem effective_proxy_native_local_row {T : Type*}
    (S : Finset T) (w a b c z₁ z₂ Θ : T→ℝ) {z₀ ρ X Y D u m B : ℝ}
    (hD : 0<D) (hm : Real.exp (-u)/2≤ m)
    (hρ : 0≤ρ) (hr : ρ≤1/100) (hX : 0≤X) (hY : 0≤Y)
    (hw : ∀ q∈S,0≤w q) (hM : (∑ q∈S,w q)≤21/20)
    (hb : ∀ q∈S,|b q|≤ρ) (hc : ∀ q∈S,|c q|≤ρ)
    (h0 : ∀ q∈S,|a q-z₀|≤Y) (h1 : ∀ q∈S,|b q-z₁ q|≤Y)
    (h2 : ∀ q∈S,|c q-z₂ q|≤Y) (hz₀ : |z₀|≤X)
    (hz₁ : ∀ q∈S,|z₁ q|≤X) (hz₂ : ∀ q∈S,|z₂ q|≤X)
    (hΘ : (∑ q∈S,|Θ q|)/(D*(Real.exp (-u))^3)≤B*Real.exp (3*u)) :
    |-(∑ q∈S,w q*((1+a q)*(1+b q)*(1+c q)-(1+z₀)))-
      (∑ q∈S,(Real.exp (2*u)/D)*(Θ q/m))|≤(2*B)*Real.exp (3*u)+4*Y+(5/2)*X := by
  have H₁ := effective_proxy_local_row S w a b c z₁ z₂ z₀ ρ X Y hρ hr hX hY hw hM
    hb hc h0 h1 h2 hz₀ hz₁ hz₂
  have H₂ := effective_proxy_local_source_row S Θ hD hm hΘ
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  linarith only [H₁,H₂]

theorem effective_proxy_native_local_history {D u M₁ M₂ z₁ z₂ Z₁ Z₂ X Y ρ : ℝ}
    (hD : 0<D) (hρ : ρ≤1)
    (hM₁ : 0≤M₁) (hM₁' : M₁≤2*Real.exp (-u))
    (hM₂ : 0≤M₂) (hM₂' : M₂≤2*Real.exp (-u))
    (hZ : |Z₂|≤ρ) (hz₁ : |z₁|≤X) (hz₂ : |z₂|≤X)
    (hd₁ : |Z₁-z₁|≤Y) (hd₂ : |Z₂-z₂|≤Y) :
    |(Real.exp (2*u)/D)*(M₁*M₂)*((1+Z₁)*(1+Z₂)-1)|≤(12/D)*(X+Y) := by
  apply effective_proxy_local_history_rate hD hρ _ hZ hz₁ hz₂ hd₁ hd₂
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ Real.exp (2*u)/D*((2*Real.exp (-u))*(2*Real.exp (-u))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hM₁' hM₂' hM₂ (by positivity)) (by positivity)
    _ = 4/D := by
      have h := effective_proxy_phase_square u
      have hx : Real.exp (2*u)/D*(2*Real.exp (-u)*(2*Real.exp (-u))) =
          (4/D)*(Real.exp (2*u)*(Real.exp (-u))^2) := by ring
      rw [hx,h,mul_one]

#print axioms effective_proxy_native_local_row
#print axioms effective_proxy_native_local_history
end
end JSP960.TrueFourCycle
