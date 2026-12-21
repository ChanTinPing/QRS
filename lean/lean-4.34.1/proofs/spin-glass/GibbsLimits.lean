module

public import FVTail
public import FVGibbsCylinder
public import FVGibbsLimit
public import FVGibbsFinite
public import FVGibbsFlow
public import FVDLR
public import FiniteVariance
@[expose] public section

/-!
# Gibbs limits along a deterministic exhaustion

Every occurrence of the positive exterior below uses the same intervals
and the same infinite disorder array. The subsequence and its limiting
state may depend on the disorder. The choices of intervals never do.
-/
namespace FVGibbs
open MeasureTheory ProbabilityTheory Filter FVExterior BoundaryGap
open InfiniteExterior (Ω)
open WeakUniqueness (contrast)
open scoped Topology
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {σ β : ℝ} {j : Selection}

/-- All conclusions here hold simultaneously at the specified disorder.
The two signs refer to the one-site spin observable of an actual law
on the product space. The reversed state solves the Gibbs equations
even without symmetry of the coupling distribution. -/
structure Limits (β σ : ℝ) (j : Selection) (ν : Measure ℝ) (ω : Ω) : Prop where
  asymmetric : ∃ p : State, IsLimit β σ j ω p ∧ Gibbs β σ ω p ∧
    reverse p ≠ p ∧ Gibbs β σ ω (reverse p) ∧
    (FVChaos.Symmetric ν → IsLimit β σ j ω (reverse p))
  cylinders : ∀ i : ℤ, 0 < limsup (fun n => |cylinderGap (plus β σ j n ω) i|) atTop ∧
    ¬ Tendsto (fun n => cylinderGap (plus β σ j n ω) i) atTop (𝓝 0)
  symmetric : FVChaos.Symmetric ν →
    (∀ p, IsLimit β σ j ω p → IsLimit β σ j ω (reverse p)) ∧
    ∀ i : ℤ,
      limsup (fun n => code (plus β σ j n ω) [i]) atTop =
        -liminf (fun n => code (plus β σ j n ω) [i]) atTop ∧
      0 < limsup (fun n => code (plus β σ j n ω) [i]) atTop

theorem on_exhaustion (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hs : 1/2 < σ) (hb : 0 < β)
    (w : Witness ν σ β j) : ∀ᵐ ω ∂μ ν, Limits β σ j ν ω := by
  have hr : ∀ᵐ ω ∂μ ν, FVChaos.Symmetric ν →
      (∀ p, IsLimit β σ j ω p → IsLimit β σ j ω (reverse p)) ∧
      ∀ i : ℤ,
        limsup (fun n => code (plus β σ j n ω) [i]) atTop =
          -liminf (fun n => code (plus β σ j n ω) [i]) atTop ∧
        0 < limsup (fun n => code (plus β σ j n ω) [i]) atTop := by
    by_cases h : FVChaos.Symmetric ν
    · filter_upwards [reversal β hs hm hv h w.middle,
        FVChaos.oscillation hi hm hv hs hb h w.middle w.failure] with ω hr ho
      intro _
      refine ⟨hr,?_⟩
      simp only [code_plus]
      exact ho
    · exact ae_of_all _ fun _ h' => (h h').elim
  have hg := good_limit w.middle w.gap (FVTail.bound hi hm hv hs hb j)
  filter_upwards [hg,finite_balance hs hm hv β j,hr,single_cylinders hi hm hv hb w]
    with ω hω hbal hrev hc
  obtain ⟨p,hp,hne⟩ := hω
  obtain ⟨hf,hb'⟩ := limit_balance w.middle hp hbal
  have hG := gibbs_of_balance hf hb'
  obtain ⟨u,hu,ht,_⟩ := hp
  have hl : IsLimit β σ j ω p := ⟨u,hu,ht⟩
  exact ⟨⟨p,hl,hG,hne,reverse_gibbs hG,fun h => (hrev h).1 p hl⟩,hc,hrev⟩

/-- Theorem 5, including the choice of the deterministic intervals for
an arbitrary centred law of finite positive variance. -/
theorem theorem_five (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hs : 1/2 < σ) (hu : σ < 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ β ≥ B, ∃ j : Selection,
      Witness ν σ β j ∧ ¬ TendstoInMeasure (μ ν) (contrast project β σ j) atTop (fun _ => 0) ∧
      ∀ᵐ ω ∂μ ν, Limits β σ j ν ω := by
  obtain ⟨B,hB,h⟩ := FVOrder.separation hi hm hv hs hu
  refine ⟨B,hB,?_⟩
  intro β hβ
  obtain ⟨j,hj⟩ := witness_of_separation (h β hβ)
  exact ⟨j,hj,hj.no_convergence,
    on_exhaustion hi hm hv hs (zero_lt_one.trans_le (hB.trans hβ)) hj⟩

/-- Theorems 2 and 5 on the same Gaussian exhaustion. Every volume
has the stated squared gap, including the first interval. Both states
are limits with the same positive exterior. -/
theorem gaussian (hs : 1/2 < σ) (hu : σ < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ β > B, ∃ j : Selection,
      Witness (gaussianReal 0 1) σ β j ∧
      (∀ n, 2 ≤ ∫ ω, contrast project β σ j n ω ^ 2 ∂μ (gaussianReal 0 1)) ∧
      (∀ᵐ ω ∂μ (gaussianReal 0 1),
        (∃ p : State, IsLimit β σ j ω p ∧ Gibbs β σ ω p ∧ reverse p ≠ p ∧
          IsLimit β σ j ω (reverse p) ∧ Gibbs β σ ω (reverse p)) ∧
        (∀ i : ℤ, ¬ Tendsto (fun n => cylinderGap (plus β σ j n ω) i) atTop (𝓝 0)) ∧
        ∀ i : ℤ,
          limsup (fun n => code (plus β σ j n ω) [i]) atTop =
            -liminf (fun n => code (plus β σ j n ω) [i]) atTop ∧
          0 < limsup (fun n => code (plus β σ j n ω) [i]) atTop) := by
  obtain ⟨B,hB,h⟩ := gaussian_witness hs hu
  refine ⟨B,hB,?_⟩
  intro β hβ
  obtain ⟨j,w,hj⟩ := h β hβ
  refine ⟨j,w,hj,?_⟩
  filter_upwards [on_exhaustion gaussian_integrable gaussian_centered gaussian_variance hs
    (hB.trans hβ) w] with ω hω
  obtain ⟨p,hp,hg,hne,hr,ht⟩ := hω.asymmetric
  exact ⟨⟨p,hp,hg,hne,ht gaussian_symmetric,hr⟩,fun i => (hω.cylinders i).2,
    (hω.symmetric gaussian_symmetric).2⟩

end
end FVGibbs
