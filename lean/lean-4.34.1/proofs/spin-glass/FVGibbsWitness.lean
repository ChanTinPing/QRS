module

public import FVGibbsSpec
public import Phase
@[expose] public section

/-!
# A common deterministic witness across the boundary and Gibbs tests

The Gaussian exterior was first constructed from a mean-square version.
Its simultaneous almost sure identification by the natural two-ray
cutoffs gives an exact bridge to the common finite-variance projection.
No new selection or deletion of small volumes is needed in this case.
-/

namespace FVGibbs
open MeasureTheory ProbabilityTheory Filter FVExterior BoundaryGap
open WeakUniqueness (contrast)
open scoped Topology
noncomputable section

structure Witness (ν : Measure ℝ) (σ β : ℝ) (j : Selection) : Prop where
  middle : Middle j
  nested : Monotone (block j)
  exhaust : ∀ x : ℤ, ∃ N, ∀ n ≥ N, x ∈ block j n
  origin : ∀ n, left j n + (j n).val = 0
  gap : ∀ᶠ n in atTop, 2 ≤ ∫ ω, contrast project β σ j n ω ^ 2 ∂μ ν
  failure : ¬ ∀ᵐ ω ∂μ ν, Tendsto (fun n => contrast project β σ j n ω) atTop (𝓝 0)

variable {ν : Measure ℝ} {σ β : ℝ} {j : Selection}

theorem witness_of_separation (h : FVExterior.Separation ν σ β) :
    ∃ j : Selection, Witness ν σ β j := by
  obtain ⟨_,j,hj,hn,he,ho,hg,_,hf,_⟩ := h
  exact ⟨j,hj,hn,he,ho,hg,hf⟩

theorem Witness.no_convergence [IsProbabilityMeasure ν] (h : Witness ν σ β j) :
    ¬ TendstoInMeasure (μ ν) (contrast project β σ j) atTop (fun _ => 0) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h.gap
  have hf (n : ℕ) : Measurable (contrast project β σ j n) :=
    (measurable_difference β σ (j n)).comp (measurable_project _ _ _)
  intro ht
  exact BoundaryGap.no_convergence (f := contrast project β σ j ∘ (fun n => n+N))
    (fun _ => hf _) (fun n _ => abs_difference β σ (j (n+N)) _)
    (fun n => hN (n+N) (Nat.le_add_left _ _)) (ht.comp (tendsto_add_atTop_nat N))

theorem gaussian_project (hσ : 1/2 < σ) :
    ∀ᵐ ω ∂μ (gaussianReal 0 1), ∀ L z,
      project L z σ ω = InfiniteExterior.project L z σ ω := by
  change ∀ᵐ ω ∂InfiniteExterior.μ, _
  filter_upwards [InfiniteExterior.all_exteriors_ae hσ] with ω hω
  intro L z
  exact Prod.ext rfl (funext fun i => (hω L z i).limsup_eq)

theorem gaussian_contrast (hσ : 1/2 < σ) (β : ℝ) (j : Selection) :
    ∀ᵐ ω ∂μ (gaussianReal 0 1), ∀ n,
      contrast project β σ j n ω = contrast InfiniteExterior.project β σ j n ω := by
  filter_upwards [gaussian_project hσ] with ω hω
  intro n
  simp only [contrast, WeakUniqueness.originMag, hω]

theorem gaussian_witness_of_separation (hσ : 1/2 < σ)
    (h : WeakUniqueness.Separation InfiniteExterior.μ InfiniteExterior.project β σ) :
    ∃ j : Selection, Witness (gaussianReal 0 1) σ β j ∧
      (∀ n, 2 ≤ ∫ ω, contrast project β σ j n ω ^ 2 ∂μ (gaussianReal 0 1)) := by
  obtain ⟨j,hj,hn,he,ho,hg,_,hf,_⟩ := h
  have heq := gaussian_contrast hσ β j
  have hg' (n : ℕ) : 2 ≤ ∫ ω, contrast project β σ j n ω ^ 2 ∂μ (gaussianReal 0 1) := by
    refine (hg n).trans_eq ?_
    exact integral_congr_ae (heq.mono fun ω hω => congrArg (· ^ 2) (hω n).symm)
  refine ⟨j,⟨hj,hn,he,ho,Eventually.of_forall hg',?_⟩,hg'⟩
  intro ht
  apply hf
  change ∀ᵐ ω ∂μ (gaussianReal 0 1), _
  filter_upwards [heq,ht] with ω hω ht'
  exact ht'.congr hω

theorem gaussian_witness (hσ : 1/2 < σ) (hu : σ < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ β > B, ∃ j : Selection, Witness (gaussianReal 0 1) σ β j ∧
      (∀ n, 2 ≤ ∫ ω, contrast project β σ j n ω ^ 2 ∂μ (gaussianReal 0 1)) := by
  obtain ⟨B,hB,h⟩ := SpinChain.low_temperature hσ hu
  exact ⟨B,hB,fun _ hb => gaussian_witness_of_separation hσ (h _ hb).2.2⟩

theorem gaussian_integrable : Integrable id (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable (by simp)

theorem gaussian_centered : (∫ x, x ∂gaussianReal 0 1) = 0 := integral_id_gaussianReal

theorem gaussian_variance : 0 < ∫ x, x^2 ∂gaussianReal 0 1 := by
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hv
  simp only [id_eq, integral_id_gaussianReal, zero_pow (by decide : 2 ≠ 0), sub_zero,
    NNReal.coe_one] at hv
  exact zero_lt_one.trans_eq hv.symm

theorem gaussian_symmetric : FVChaos.Symmetric (gaussianReal 0 1) := by
  unfold FVChaos.Symmetric
  rw [show (fun x : ℝ => -x) = fun x => (-1:ℝ)*x by ext; ring, gaussianReal_map_const_mul]
  norm_num

end
end FVGibbs
