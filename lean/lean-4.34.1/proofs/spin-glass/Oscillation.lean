module

public import Phase
public import Gauge
public import CylinderSymmetry
public import OriginSection
public import GaussianSection
@[expose] public section

/-!
# Almost sure sign oscillation at the origin

The plus exterior is kept fixed. First, a one-coordinate section argument
excludes convergence to zero, almost surely. Next, finite spin gauges and
cylinder determination give symmetry of the extreme subsequential values.
-/

namespace OriginSection
open MeasureTheory Filter InfiniteExterior ChainBoundary BoundaryGap WeakUniqueness
open scoped Topology
noncomputable section

variable {β σ : ℝ} {j : Selection}

theorem zero_probability (hj : Middle j)
    (hn : ¬ ∀ᵐ ω ∂μ, Tendsto (fun n => contrast project β σ j n ω) atTop (𝓝 0)) :
    μ (C β σ j) = 0 :=
  GaussianSection.null (measurable β σ j) (dichotomy hj) hn

/-- The sequence uses the same integer site, the same plus exterior and
the same realization of every Gaussian coupling throughout. -/
def plus (β σ : ℝ) (j : Selection) := originMag project β σ j 1

theorem difference_eq (β σ : ℝ) (j : Selection) (n : ℕ) (ω : Ω) :
    contrast project β σ j n ω = 2 * plus β σ j n ω := by
  have hs : (fun _ : Fin (BoundaryGap.size n) => (-1 : ℝ)) = -(fun _ => (1 : ℝ)) := rfl
  simp only [contrast, plus, originMag, hs, flip_mag]
  ring

theorem plus_measurable (β σ : ℝ) (j : Selection) (n : ℕ) :
    Measurable (plus β σ j n) := by
  have hm : Measurable (contrast project β σ j n) :=
    (measurable_difference β σ (j n)).comp (measurable_project _ _ _)
  have he : plus β σ j n = fun ω => contrast project β σ j n ω / 2 := by
    funext ω
    rw [difference_eq]
    ring
  rw [he]
  exact hm.div_const 2

theorem bound (β σ : ℝ) (j : Selection) (n : ℕ) (ω : Ω) : |plus β σ j n ω| ≤ 1 :=
  magnetization_bound β σ (fun _ => 1) (j n) _

theorem sign_symmetry (β : ℝ) (hσ : 1/2 < σ) (hj : Middle j) :
    ∀ᵐ ω ∂μ, limsup (fun n => plus β σ j n ω) atTop =
      -liminf (fun n => plus β σ j n ω) atTop := by
  apply CylinderSymmetry.symmetry (plus_measurable β σ j) (bound β σ j)
  intro S
  let U := insert (0 : ℤ) (S.image Prod.fst ∪ S.image Prod.snd)
  have h0 : 0 ∈ U := Finset.mem_insert_self _ _
  refine ⟨Gauge.flip U, Gauge.preserving U, ?_, Gauge.origin_flip U h0 β hσ hj⟩
  intro ω e he
  have h₁ : e.1 ∈ U :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he))
  have h₂ : e.2 ∈ U :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd he))
  simp [Gauge.flip, Gauge.sign, h₁, h₂]

theorem oscillates (hσ : 1/2 < σ) (hj : Middle j)
    (hn : ¬ ∀ᵐ ω ∂μ, Tendsto (fun n => contrast project β σ j n ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, limsup (fun n => plus β σ j n ω) atTop =
      -liminf (fun n => plus β σ j n ω) atTop ∧
      0 < limsup (fun n => plus β σ j n ω) atTop := by
  have hz : ∀ᵐ ω ∂μ, ω ∉ C β σ j := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using zero_probability hj hn
  filter_upwards [hz, sign_symmetry β hσ hj] with ω hω he
  refine ⟨he,CylinderSymmetry.positive (fun n => bound β σ j n ω) he ?_⟩
  intro h
  apply hω
  change Tendsto (fun n => contrast project β σ j n ω) atTop (𝓝 0)
  simp only [difference_eq]
  simpa only [mul_zero] using h.const_mul 2

/-- Gaussian case of the fixed-exterior oscillation theorem at the origin.
The exhaustion is deterministic and the amplitude can depend on the sample. -/
theorem fixed_site (hσ : 1/2 < σ) (hu : σ < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ β > B, ∃ j : Selection, Middle j ∧ Monotone (block j) ∧
      (∀ x : ℤ, ∃ N, ∀ n ≥ N, x ∈ block j n) ∧ (∀ n, left j n + (j n).val = 0) ∧
      (∀ n, 2 ≤ ∫ ω, contrast project β σ j n ω ^ 2 ∂μ) ∧
      (∀ᵐ ω ∂μ, limsup (fun n => plus β σ j n ω) atTop =
        -liminf (fun n => plus β σ j n ω) atTop ∧
        0 < limsup (fun n => plus β σ j n ω) atTop) := by
  obtain ⟨B,hB,hs⟩ := SpinChain.low_temperature hσ hu
  refine ⟨B,hB,?_⟩
  intro β hb
  obtain ⟨j,hj,hm,hx,ho,hg,_,hn,_⟩ := (hs β hb).2.2
  exact ⟨j,hj,hm,hx,ho,hg,oscillates hσ hj hn⟩

end
end OriginSection
