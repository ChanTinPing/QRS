module

public import FVGibbsSpec
@[expose] public section

/-!
# Single-site detailed balance with distance-ordered fields
-/

namespace FVGibbs
open MeasureTheory Filter FVExterior BoundaryGap
open InfiniteExterior (Ω)
open scoped Topology
noncomputable section

def toggle (i : ℤ) (s : Config) : Config := Function.update s i (!(s i))

def localField (β σ : ℝ) (ω : Ω) (i : ℤ) (s : Config) :=
  limsup (fun r => trunc β σ ω i r s) atTop

def c (β σ : ℝ) (ω : Ω) (i : ℤ) (s : Config) :=
  1 / (1 + Real.exp (2 * spin s i * localField β σ ω i s))

def Balance (β σ : ℝ) (ω : Ω) (p : State) (i : ℤ) : Prop :=
  ∀ f : Config → ℝ, Continuous f →
    (∫ s, f s * c β σ ω i s ∂(p : Measure Config)) =
      ∫ s, f (toggle i s) * c β σ ω i s ∂(p : Measure Config)

def Fields (β σ : ℝ) (ω : Ω) (p : State) : Prop :=
  ∀ᵐ s ∂(p : Measure Config), ∀ i : ℤ,
    Tendsto (fun r => trunc β σ ω i r s) atTop (𝓝 (localField β σ ω i s))

end
end FVGibbs
