module

public import GibbsLimits
@[expose] public section

/-!
# Conditional Gibbs equations in integral form

The intervals are fixed before sampling the couplings. Each sample may use
its own subsequences. The same plus exterior, exhaustion and sample occur
for both subsequences. The exterior fields use paired distance shells.
-/

namespace FVGibbs
open MeasureTheory Filter FVExterior BoundaryGap
open InfiniteExterior (Ω)
open scoped Topology
noncomputable section

variable {ν : Measure ℝ} {σ β : ℝ} {j : Selection} {ω : Ω}

/-- A limiting probability law with the finite-region conditional
identities. The exterior test is allowed to be unbounded and integrable.
The field convergence holds on one spin event for every region and site. -/
theorem conditional (h : Limits β σ j ν ω) :
    ∃ (p : State) (u : ℕ → ℕ), StrictMono u ∧
      Tendsto (fun n => plus β σ j (u n) ω) atTop (𝓝 p) ∧ reverse p ≠ p ∧
      (∀ᵐ s ∂(p : Measure Config), ∀ (Λ : Finset ℤ) (i : ℤ),
        Tendsto (fun r => exteriorTrunc β σ ω Λ i r s) atTop (𝓝 (exterior β σ ω Λ i s))) ∧
      (∀ (Λ : Finset ℤ) (f : Pattern Λ → ℝ) (g : Config → ℝ),
        (∀ s t, (∀ i ∉ Λ, s i = t i) → g s = g t) → Measurable g →
        Integrable g (p : Measure Config) →
        (∫ s, g s * f (restrictSpin Λ s) ∂(p : Measure Config)) =
          ∫ s, g s * (∑ x, gamma β σ ω Λ s x * f x) ∂(p : Measure Config)) ∧
      (ν.map (fun x : ℝ => -x) = ν → ∃ v : ℕ → ℕ, StrictMono v ∧
        Tendsto (fun n => plus β σ j (v n) ω) atTop (𝓝 (reverse p))) := by
  obtain ⟨p,⟨u,hu,ht⟩,hp,hne,_,hr⟩ := h.asymmetric
  refine ⟨p,u,hu,ht,hne,?_,?_,hr⟩
  · filter_upwards [hp.exterior] with s hs
    exact fun Λ i => (hs Λ i).1
  · exact fun Λ f _ hg hm hi => (hp.dlr Λ).integral f hg hm hi

/-- The signed oscillation is that of the spin expectation itself,
simultaneously at all sites of the full sequence. -/
theorem oscillation_integrals (h : Limits β σ j ν ω) (hs : ν.map (fun x : ℝ => -x) = ν) :
    ∀ i : ℤ,
      limsup (fun n => ∫ s, spin s i ∂(plus β σ j n ω : Measure Config)) atTop =
        -liminf (fun n => ∫ s, spin s i ∂(plus β σ j n ω : Measure Config)) atTop ∧
      0 < limsup (fun n => ∫ s, spin s i ∂(plus β σ j n ω : Measure Config)) atTop := by
  simpa only [code,word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    using (h.symmetric hs).2

/-- Low temperature for any centred, nondegenerate law of finite
variance. The temperature and the intervals precede the common almost
sure statement. No disorder symmetry is required for the first limit. -/
theorem threshold [IsProbabilityMeasure ν] (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hs : 1/2 < σ) (hu : σ < 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ β ≥ B, ∃ j : Selection,
      Monotone (block j) ∧ (∀ i : ℤ, ∃ N, ∀ n ≥ N, i ∈ block j n) ∧
      (∀ n, size n ≤ 4*(j n).val ∧ 4*(j n).val < 3*size n) ∧
      ∀ᵐ ω ∂μ ν,
        (∃ (p : State) (u : ℕ → ℕ), StrictMono u ∧
          Tendsto (fun n => plus β σ j (u n) ω) atTop (𝓝 p) ∧ reverse p ≠ p ∧
          (∀ᵐ s ∂(p : Measure Config), ∀ (Λ : Finset ℤ) (i : ℤ),
            Tendsto (fun r => exteriorTrunc β σ ω Λ i r s) atTop (𝓝 (exterior β σ ω Λ i s))) ∧
          (∀ (Λ : Finset ℤ) (f : Pattern Λ → ℝ) (g : Config → ℝ),
            (∀ s t, (∀ i ∉ Λ, s i = t i) → g s = g t) → Measurable g →
            Integrable g (p : Measure Config) →
            (∫ s, g s * f (restrictSpin Λ s) ∂(p : Measure Config)) =
              ∫ s, g s * (∑ x, gamma β σ ω Λ s x * f x) ∂(p : Measure Config)) ∧
          (ν.map (fun x : ℝ => -x) = ν → ∃ v : ℕ → ℕ, StrictMono v ∧
            Tendsto (fun n => plus β σ j (v n) ω) atTop (𝓝 (reverse p)))) ∧
        (ν.map (fun x : ℝ => -x) = ν → ∀ i : ℤ,
          limsup (fun n => ∫ s, spin s i ∂(plus β σ j n ω : Measure Config)) atTop =
            -liminf (fun n => ∫ s, spin s i ∂(plus β σ j n ω : Measure Config)) atTop ∧
          0 < limsup (fun n => ∫ s, spin s i ∂(plus β σ j n ω : Measure Config)) atTop) := by
  obtain ⟨B,hB,h⟩ := theorem_five hi hm hv hs hu
  refine ⟨B,hB,?_⟩
  intro β hβ
  obtain ⟨j,hj,_,ha⟩ := h β hβ
  refine ⟨j,hj.nested,hj.exhaust,hj.middle,?_⟩
  filter_upwards [ha] with ω hω
  exact ⟨conditional hω,oscillation_integrals hω⟩

end
end FVGibbs
