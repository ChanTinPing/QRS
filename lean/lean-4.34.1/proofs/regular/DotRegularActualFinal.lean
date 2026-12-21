module

public import DotRegularAnchorApply
public import DotRegularDescent
@[expose] public section

/-! The complete original simple regular graph endpoint. Both fixed
outer signs and the model-specific positive inputs are discharged. -/
open Filter
open scoped Topology Classical
noncomputable section
namespace Response.Regular.DotOuter

theorem regular_sides_actual :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, 3 ≤ d →
      (d < locator k ∨ d = locator k ∧ positiveAt k →
        Tendsto (cdf d k) (admissible d) (𝓝 1)) ∧
      (locator k < d ∨ d = locator k ∧ ¬positiveAt k →
        Tendsto (cdf d k) (admissible d) (𝓝 0)) :=
  regular_sides_from_anchors degree_descent_actual positive_outer_anchors positive_at_locator_wide

theorem regular_chromatic_actual :
    ∀ᶠ d : ℕ in atTop, Tendsto (mass d (exactAnswer d)) (admissible d) (𝓝 1) :=
  regular_chromatic_of_degree_descent degree_descent_actual

#print axioms regular_sides_actual
#print axioms regular_chromatic_actual
end Response.Regular.DotOuter

