module

public import MetastateTailCore
public import MetastateJoint
public import FVTail
@[expose] public section

/-!
# The maximal distance-tail estimate in a joint weak limit

We sample a configuration from the state while retaining its disorder.
The event that some finite truncation exceeds the prescribed tolerance
is open in the product of the two microscopic spaces.
-/

namespace FVGibbs.Metastate
open MeasureTheory Filter Real FVExterior BoundaryGap
open InfiniteExterior (Ω)
open scoped Topology
noncomputable section

private def sampled (z : Ω × State) : ProbabilityMeasure (Ω × Config) :=
  (diracProba z.1).prod z.2

private theorem continuous_sampled : Continuous sampled :=
  ProbabilityMeasure.continuous_prod.comp
    ((continuous_diracProba.comp continuous_fst).prodMk continuous_snd)

private def event (β σ : ℝ) (i : ℤ) (r : ℕ) (ε : ℝ) :=
  {z : Ω × Config | z.2 ∈ bad β σ z.1 i r ε}

private theorem open_event (β σ : ℝ) (i : ℤ) (r : ℕ) (ε : ℝ) :
    IsOpen (event β σ i r ε) := by
  have ht (m : ℕ) : Continuous (fun z : Ω × Config => trunc β σ z.1 i m z.2) := by
    have hs := continuous_spin
    unfold trunc coeff
    fun_prop
  change IsOpen {z : Ω × Config | ∃ m : ℕ, r < m ∧
    ε < |trunc β σ z.1 i m z.2 - trunc β σ z.1 i r z.2|}
  rw [Set.ofPred_exists]
  refine isOpen_iUnion fun m => ?_
  by_cases h : r < m
  · simp only [h, true_and]
    exact isOpen_lt continuous_const ((ht m).sub (ht r)).abs
  · simp [h]

private theorem sampled_real (β σ : ℝ) (i : ℤ) (r : ℕ) (ε : ℝ) (z : Ω × State) :
    (sampled z : Measure (Ω × Config)).real (event β σ i r ε) =
      (z.2 : Measure Config).real (bad β σ z.1 i r ε) := by
  rw [measureReal_def, sampled, ProbabilityMeasure.toMeasure_prod]
  change ((Measure.dirac z.1).prod (z.2 : Measure Config) (event β σ i r ε)).toReal = _
  rw [Measure.dirac_prod, Measure.map_apply
    (show Measurable (Prod.mk z.1 : Config → Ω × Config) from measurable_const.prodMk measurable_id)
    (open_event β σ i r ε).measurableSet]
  rfl

theorem measurable_tail (β σ : ℝ) (i : ℤ) (r : ℕ) (ε : ℝ) :
    Measurable (fun z : Ω × State => (z.2 : Measure Config).real (bad β σ z.1 i r ε)) := by
  simp_rw [← sampled_real]
  exact measurable_sample_open sampled continuous_sampled (open_event β σ i r ε)

theorem maximal_tail {ν : Measure ℝ} [IsProbabilityMeasure ν] {β σ ε : ℝ}
    {j : Selection} {u : ℕ → ℕ} {ρ : ProbabilityMeasure (Ω × State)}
    (w : Witness ν σ β j) (hu : StrictMono u)
    (ht : Tendsto (fun n => joint ν β σ j (u n)) atTop (𝓝 ρ))
    (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν)
    (hs : 1/2 < σ) (hb : 0 < β) (i : ℤ) (r : ℕ) (he : 0 < ε) :
    (∫ z, (z.2 : Measure Config).real (bad β σ z.1 i r ε) ∂(ρ : Measure (Ω × State))) ≤
      FVTail.tail ν β σ r / ε^2 + √(FVTail.tail ν β σ r / 2) := by
  simp_rw [← sampled_real]
  refine open_bound sampled continuous_sampled (open_event β σ i r ε) ht ?_
  filter_upwards [hu.tendsto_atTop.eventually (eventually_atTop.mpr (w.exhaust i))] with n hn
  have h : Measurable (fun ω => (ω,plus β σ j (u n) ω)) :=
    measurable_id.prodMk (measurable_plus β σ j (u n))
  simp only [coe_joint, sampled_real]
  rw [integral_map h.aemeasurable (measurable_tail β σ i r ε).aestronglyMeasurable]
  exact FVTail.maximal_tail hi hm hv hs hb hn r he

end
end FVGibbs.Metastate
