module

public import GibbsEquations
@[expose] public section

/-!
# Order, separation and limit states under an ordinary variance hypothesis

The statement below starts with a real probability law, a finite second
moment, mean zero and positive variance. For every sufficiently large
fixed inverse temperature the same deterministic intervals witness both
the contrast at the origin and the assertions about Gibbs limits.
-/

namespace Disorder
open MeasureTheory ProbabilityTheory Filter FVExterior BoundaryGap FVGibbs
open WeakUniqueness (contrast)
open scoped Topology
noncomputable section
universe u

/-- Theorems 4 and 5 on one exhaustion. The joint limit allows arbitrary
relative rates. In the uniform assertion only the extra hypothesis of
absence of atoms is used. No symmetry is needed for the cylinder gaps or
the existence of an asymmetric Gibbs state. -/
theorem finite_variance {ν : Measure ℝ} [IsProbabilityMeasure ν] {σ : ℝ}
    (h₂ : Integrable (fun x : ℝ => x^2) ν)
    (hm : (∫ x, x ∂ν) = 0) (hvar : 0 < Var[id; ν]) (hs : 1/2 < σ) (hu : σ < 1) :
    (∀ per : Bool, Tendsto (fun b : ℝ × ℕ => sInf (FVOrder.values.{u} ν per σ b.1 b.2))
      atTop (𝓝 1)) ∧
    (NullSingletonClass ν → ∀ ε : ℝ, 0 < ε → ∀ᶠ β in atTop,
      ∀ L : ℕ, 0 < L → ∀ per : Bool, dist (sInf (FVOrder.values.{u} ν per σ β L)) 1 < ε) ∧
    (∃ B : ℝ, 1 ≤ B ∧ ∀ β ≥ B, ∃ j : Selection,
      Monotone (block j) ∧ (∀ i : ℤ, ∃ N, ∀ n ≥ N, i ∈ block j n) ∧
      (∀ n, left j n + ((j n).val : ℤ) = 0) ∧
      (∀ᶠ n in atTop, 2 ≤ ∫ ω, contrast project β σ j n ω ^ 2 ∂μ ν) ∧
      (¬ TendstoInMeasure (μ ν) (contrast project β σ j) atTop (fun _ => 0)) ∧
      ∀ᵐ ω ∂μ ν, (∀ i : ℤ, ¬ Tendsto
        (fun n => cylinderGap (plus β σ j n ω) i) atTop (𝓝 0)) ∧
        (∃ p : State, IsLimit β σ j ω p ∧ Gibbs β σ ω p ∧ reverse p ≠ p ∧
          Gibbs β σ ω (reverse p) ∧
          (ν.map (fun x : ℝ => -x) = ν → IsLimit β σ j ω (reverse p))) ∧
        (ν.map (fun x : ℝ => -x) = ν → ∀ i : ℤ,
          limsup (fun n => ∫ s, spin s i ∂(plus β σ j n ω : Measure Config)) atTop =
            -liminf (fun n => ∫ s, spin s i ∂(plus β σ j n ω : Measure Config)) atTop ∧
          0 < limsup (fun n => ∫ s, spin s i ∂(plus β σ j n ω : Measure Config)) atTop)) := by
  have h2 : MemLp id 2 ν := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr h₂
  have hi : Integrable id ν := h2.integrable (by norm_num)
  rw [variance_eq_sub h2] at hvar
  change 0 < (∫ x, x^2 ∂ν) - (∫ x, x ∂ν)^2 at hvar
  rw [hm, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hvar
  obtain ⟨hj,ha,_⟩ := FVOrder.theorem_four.{u} hi hm hvar hs hu
  obtain ⟨B,hB,h⟩ := theorem_five hi hm hvar hs hu
  refine ⟨hj,ha,B,hB,?_⟩
  intro β hβ
  obtain ⟨j,hj,hp,hω⟩ := h β hβ
  refine ⟨j,hj.nested,hj.exhaust,hj.origin,hj.gap,hp,?_⟩
  filter_upwards [hω] with ω hw
  exact ⟨fun i => (hw.cylinders i).2, hw.asymmetric, oscillation_integrals hw⟩

end
end Disorder
