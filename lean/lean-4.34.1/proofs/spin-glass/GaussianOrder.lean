module

public import IndependentWeights
public import ChainHigh
@[expose] public section

/-!
# The Gaussian overlap theorem

For each metric and observable the infimum ranges over every positive
length and every independent law of the prior weights, including point
masses. The auxiliary probability space may lie in any fixed universe.
The internal average normalizes the weights separately at each disorder
and prior realization before the outer integral is taken.
-/

namespace GaussianOrder
open MeasureTheory SpinChain Filter
open scoped Topology
noncomputable section
universe u

def values (per : Bool) (σ β : ℝ) (φ : ℝ → ℝ) : Set ℝ :=
  {v | ∃ (L : ℕ) (_ : 0 < L) (Ω : Type u) (_ : MeasurableSpace Ω)
      (κ : Measure Ω) (_ : IsProbabilityMeasure κ) (p : Ω → Spin L → ℝ),
      (∀ x, Measurable (fun ω => p ω x)) ∧
      (∀ᵐ ω ∂κ, (∀ x, 0 ≤ p ω x) ∧ ∑ x, p ω x ≠ 0) ∧
      v = ∫ ω, expect per β σ (p ω) (fun z => φ (overlap z)) ∂κ}

theorem nonempty_values (per : Bool) (σ β : ℝ) (φ : ℝ → ℝ) :
    (values.{u} per σ β φ).Nonempty := by
  let Ω := PUnit.{u+1}
  let : MeasurableSpace Ω := ⊤
  refine ⟨_, 1, zero_lt_one, Ω, inferInstance, Measure.dirac PUnit.unit, inferInstance,
    fun _ _ => 1, fun _ => measurable_const, ae_of_all _ (fun _ => ⟨fun _ => zero_le_one, ?_⟩), rfl⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact_mod_cast Fintype.card_ne_zero

theorem infimum_close {per : Bool} {σ β ε : ℝ} {φ : ℝ → ℝ} (he : 0 < ε)
    (h : ∀ v ∈ values.{u} per σ β φ, 1 - ε/2 < v ∧ v ≤ 1) :
    dist (sInf (values.{u} per σ β φ)) 1 < ε := by
  let S := values.{u} per σ β φ
  have hn : S.Nonempty := nonempty_values _ _ _ _
  have ha : 1 - ε/2 ∈ lowerBounds S := fun _ hx => (h _ hx).1.le
  have hl : 1 - ε/2 ≤ sInf S := le_csInf hn ha
  obtain ⟨x,hx⟩ := hn
  have hu : sInf S ≤ 1 := (csInf_le ⟨_,ha⟩ hx).trans (h _ hx).2
  change dist (sInf S) 1 < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- A single temperature threshold works for both metrics and observables. -/
theorem uniform {σ ε : ℝ} (hs : 1/2 < σ) (hu : σ < 1) (he : 0 < ε) :
    ∀ᶠ β in atTop, ∀ per : Bool,
      dist (sInf (values.{u} per σ β (fun q => |q|))) 1 < ε ∧
      dist (sInf (values.{u} per σ β (fun q => q^2))) 1 < ε := by
  obtain ⟨B,h⟩ := order_independent.{u} hs hu (half_pos he)
  filter_upwards [eventually_ge_atTop B] with β hβ
  intro per
  constructor
  · apply infimum_close he
    rintro v ⟨L,hL,Ω,m,κ,hκ,p,hp,hv,rfl⟩
    have ht := h β hβ L hL per κ p hp hv
    exact ⟨ht.1,ht.2.1⟩
  · apply infimum_close he
    rintro v ⟨L,hL,Ω,m,κ,hκ,p,hp,hv,rfl⟩
    exact (h β hβ L hL per κ p hp hv).2.2

/-- Theorem 1. The high-temperature bound is for constant weights only. -/
theorem theorem_one {σ : ℝ} (hs : 1/2 < σ) (hu : σ < 1) :
    (∀ per : Bool,
      Tendsto (fun β => sInf (values.{u} per σ β (fun q => |q|))) atTop (𝓝 1) ∧
      Tendsto (fun β => sInf (values.{u} per σ β (fun q => q^2))) atTop (𝓝 1)) ∧
    (∃ b : ℝ, 0 < b ∧ ∀ β : ℝ, |β| ≤ b → ∀ L : ℕ, 0 < L → ∀ per : Bool,
      expect per β σ (fun _ : Spin L => 1) (fun z => overlap z ^ 2) ≤ 2 / (L : ℝ)) := by
  refine ⟨fun per => ?_, high_temperature hs⟩
  exact ⟨Metric.tendsto_nhds.mpr fun _ he => (uniform.{u} hs hu he).mono fun _ h => (h per).1,
    Metric.tendsto_nhds.mpr fun _ he => (uniform.{u} hs hu he).mono fun _ h => (h per).2⟩

end
end GaussianOrder
