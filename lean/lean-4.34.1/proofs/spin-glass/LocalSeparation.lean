module

public import Phase
public import BoundaryTail
public import TailInvariant
@[expose] public section

/-!
# Failure of local agreement almost surely

A countable family of fixed spin products suffices. Here the witnessing
product may depend on the disorder. In the accompanying second moment
test the site is always zero.
-/

namespace BoundaryTail
open MeasureTheory ProbabilityTheory Filter BoundaryGap InfiniteExterior
open scoped Topology
noncomputable section

theorem null {β σ : ℝ} {j : Selection} (hj : Middle j)
    (hn : ¬ ∀ᵐ ω ∂μ, Tendsto (fun n => WeakUniqueness.contrast project β σ j n ω)
      atTop (𝓝 0)) :
    μ (E β σ j) = 0 :=
  TailInvariant.null (fun _ : ℤ × ℤ => gaussianReal 0 1) (measurable β σ j)
    (TailInvariant.stable_of_update (stable hj)) (fun _ h => origin h) hn

/-- Every site in a fixed word is eventually in the tested interval. -/
theorem eventually_inside {j : Selection} (hj : Middle j) (w : List ℤ) :
    ∀ᶠ n in atTop, ∀ i ∈ w, i ∈ block j n := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have ht : ∀ᶠ n in atTop, i ∈ block j n := eventually_atTop.mpr (exhaust hj i)
    filter_upwards [ht,ih] with n hn hw
    simpa [hn] using hw

/-- One deterministic nested exhaustion witnesses both the lower bound
at the origin and almost sure failure of agreement on the class of
bounded local observables. -/
theorem nonmerging {σ : ℝ} (hσ : 1/2 < σ) (hu : σ < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ β > B, ∃ j : Selection,
      Middle j ∧ Monotone (block j) ∧ (∀ x : ℤ, ∃ N, ∀ n ≥ N, x ∈ block j n) ∧
      (∀ n, 2 ≤ ∫ ω, WeakUniqueness.contrast project β σ j n ω ^ 2 ∂μ) ∧
      (∀ᵐ ω ∂μ, ∃ w : List ℤ, (∀ᶠ n in atTop, ∀ i ∈ w, i ∈ block j n) ∧
        ¬ Tendsto (fun n => test β σ j w n ω) atTop (𝓝 0)) := by
  obtain ⟨B,hB,hs⟩ := SpinChain.low_temperature hσ hu
  refine ⟨B,hB,?_⟩
  intro β hb
  obtain ⟨j,hj,hm,hx,_,hg,_,hn,_⟩ := (hs β hb).2.2
  refine ⟨j,hj,hm,hx,hg,?_⟩
  have he : ∀ᵐ ω ∂μ, ω ∉ E β σ j := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using null hj hn
  filter_upwards [he] with ω hω
  obtain ⟨w,hw⟩ := not_forall.mp (show ¬ ∀ w : List ℤ,
    Tendsto (fun n => test β σ j w n ω) atTop (𝓝 0) from hω)
  exact ⟨w,eventually_inside hj w,hw⟩

end
end BoundaryTail
