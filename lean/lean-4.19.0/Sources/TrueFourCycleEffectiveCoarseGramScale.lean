module

public import TrueFourCycleEffectiveCoarseGram
import Mathlib.Tactic.FieldSimp
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

theorem effective_endpoint_weight_factors_signed_mass {P V : Type*}
    [Fintype P] [DecidableEq V] (ends : P→V×V) (w : P→ℝ) (g : V×V→ℝ) (a : V×V) :
    effectivePathEndpointMass ends (fun p=>g (ends p)*w p) a=
      g a*effectivePathEndpointMass ends w a := by
  unfold effectivePathEndpointMass
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  by_cases h : ends p=a <;> simp [h]

/-- Once endpoint survivals are normalized, the signed kernel has
natural mass A and the positive one A*sqrt(h). A per-entry centered
matrix cap c/sqrt(h) thus makes the omitted-label error small while
leaving the coarse Gram error ρ unchanged. -/
theorem effective_adjacent_gram_natural_scale {P V : Type*}
    [Fintype P] [Fintype V] [DecidableEq V]
    (ends : P→V×V) (w : P→ℝ) (B : V→V→ℝ) (bad : P→Finset V)
    {r A ρ c C : ℝ} (hr : 0<r) (hρ : 0≤ρ) (hc : 0≤c) (hC : 0≤C)
    (hne : ∀ p,(ends p).1≠(ends p).2)
    (hGram : ∀ u v,u≠v→|∑ z,B u z*B v z|≤ρ)
    (hEntry : ∀ u v,|B u v|≤c/r) (hBad : ∀ p,((bad p).card:ℝ)≤C)
    (hSigned : (∑ uv : V×V,|effectivePathEndpointMass ends w uv|)≤A)
    (hUnsigned : (∑ p,|w p|)≤A*r) :
    |∑ p,w p*(∑ z∈univ \ bad p,B (ends p).1 z*B (ends p).2 z)| ≤
      A*(ρ+C*c^2/r) := by
  have hq := div_nonneg hc hr.le
  calc
    _ ≤ ρ*(∑ uv : V×V,|effectivePathEndpointMass ends w uv|) +
          (C*(c/r)*(c/r))*(∑ p,|w p|) :=
      effective_adjacent_coarse_gram_budget ends w B bad hρ hq hne hGram hEntry hBad
    _ ≤ ρ*A+(C*(c/r)*(c/r))*(A*r) := add_le_add
      (mul_le_mul_of_nonneg_left hSigned hρ)
      (mul_le_mul_of_nonneg_left hUnsigned (by positivity))
    _ = _ := by field_simp [hr.ne']

#print axioms effective_adjacent_gram_natural_scale
end
end JSP960.TrueFourCycle
