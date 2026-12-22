module

public import GaussianOrder
public import PowerTilt
public import QuantitativeHEA
public import Disorder
public import MetastateSites
public import LegacyCode
import Mathlib.Probability.Kernel.CompProdEqIff
@[expose] public section

/-!
# Proofs of overlap order in long-range spin glasses

The original development applies Gaussian positivity to bonds across
blocks. It iterates along a chain of subintervals to bound the overlap
deficit uniformly in the chain length and uses independent Gaussian
contributions to obtain the hierarchical bounds.
The finite-variance proof uses a coupled replacement of the crossing
bonds and establishes the Gibbs equations along subsequences.
-/

namespace FVGibbs.Metastate.Sites

open MeasureTheory ProbabilityTheory Filter FVExterior BoundaryGap
open InfiniteExterior (Ω)
open scoped Topology ENNReal

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {β σ : ℝ} {j : Selection}
variable {u : ℕ → ℕ} {ρ : JointLaw}

/-- For each fixed joint weak limit a probability kernel disintegrates the
joint law over the disorder. The same asymmetric mass `a ≥ 1/2` and the
same site-wise conclusions hold for every such disintegration. Joint weak
convergence is expressed by integrals of all bounded continuous tests. -/
theorem disintegration_statistics (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hs : 1/2 < σ) (hb : 0 < β)
    (w : Witness ν σ β j) (hu : StrictMono u)
    (ht : ∀ f : BoundedContinuousFunction (Ω × State) ℝ,
      Tendsto (fun n => ∫ z, f z ∂((μ ν).map (fun ω => (ω, plus β σ j (u n) ω))))
        atTop (𝓝 (∫ z, f z ∂(ρ : Measure (Ω × State))))) :
    ∃ a : ℝ≥0∞, 1/2 ≤ a ∧
      (∃ κ : Kernel Ω State, IsMarkovKernel κ ∧ μ ν ⊗ₘ κ = (ρ : Measure (Ω × State))) ∧
      ∀ κ : Kernel Ω State, IsMarkovKernel κ → μ ν ⊗ₘ κ = (ρ : Measure (Ω × State)) →
        ∀ᵐ ω ∂μ ν, κ ω Asym = a ∧
          (∀ᵐ p ∂κ ω, Gibbs β σ ω p ∧
            ∀ i : ℤ, code p [i] ≠ 0 ↔ reverse p ≠ p) ∧
          ∀ i : ℤ, κ ω {p | code p [i] ≠ 0} = a ∧
            (FVChaos.Symmetric ν →
              κ ω {p | 0 < code p [i]} = a/2 ∧ κ ω {p | code p [i] < 0} = a/2) := by
  have hlimit : Tendsto (fun n => joint ν β σ j (u n)) atTop (𝓝 ρ) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr ht
  have hdis := (properties hi hm hv hs hb w hu hlimit).disintegration
  obtain ⟨a, ha, hstat⟩ := statistics hi hm hv hs hb w hu hlimit
  refine ⟨a, ha, ⟨conditional ρ, inferInstance, hdis⟩, ?_⟩
  intro κ hκ hκdis
  let : IsMarkovKernel κ := hκ
  have heq : κ =ᵐ[μ ν] conditional ρ :=
    Kernel.ae_eq_of_compProd_eq (hκdis.trans hdis.symm)
  filter_upwards [heq, hstat] with ω hω hw
  rw [hω]
  exact hw

end FVGibbs.Metastate.Sites
