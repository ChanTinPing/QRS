module

public import FVTailApprox
public import FVTailRestore
public import FVTailSum
@[expose] public section

/-!
# Maximal distance-tail bound for the actual plus-exterior spin law

We send the outer radius of the exposed window to infinity at fixed
volume. The resulting bound is independent of that volume. No third
moment, absolute summability or symmetry is assumed.
-/

namespace FVTail
open MeasureTheory Filter Real FVExterior FVGibbs
open BoundaryGap (Selection left block)
open InfiniteExterior (Ω)
open scoped Topology
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {β σ ε : ℝ}
    {j : Selection} {i : ℤ} {n : ℕ}

theorem finiteRisk_limit (β σ : ℝ) (j : Selection) (n : ℕ) (ω : Ω) (i : ℤ)
    (r : ℕ) (he : 0 < ε) :
    Tendsto (fun M => finiteRisk β σ j n ω i r M ε) atTop
      (𝓝 (risk β σ j n ω i r ε)) := by
  rw [risk,real_plus β σ j n ω (measurable_bad β σ ω i r ε)]
  exact tendsto_finsetSum Finset.univ (fun x _ =>
    (flag_limit β σ ω (left j n) i r ε he x).const_mul (mass β σ j n ω x))

theorem maximal_tail (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hs : 1/2 < σ) (hb : 0 < β)
    (hsite : i ∈ block j n) (r : ℕ) (he : 0 < ε) :
    (∫ ω, risk β σ j n ω i r ε ∂μ ν) ≤ tail ν β σ r / ε^2 + √(tail ν β σ r / 2) := by
  have ht : Tendsto (fun M => ∫ ω, finiteRisk β σ j n ω i r M ε ∂μ ν) atTop
      (𝓝 (∫ ω, risk β σ j n ω i r ε ∂μ ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun M => (finiteRisk_meas β σ j n i r M ε).aestronglyMeasurable)
      (integrable_const _) (fun M => ae_of_all _ fun ω => finiteRisk_bound β σ j n ω i r M ε)
      (ae_of_all _ fun ω => finiteRisk_limit β σ j n ω i r he)
  exact le_of_tendsto ht (Eventually.of_forall fun M =>
    restored_risk hi hm hv hs hsite he (tail_pos hs hv hb r) (le_tail hs hv β r M))

theorem bound (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hs : 1/2 < σ) (hb : 0 < β)
    (j : Selection) : TailBound ν β σ j := by
  intro i ε δ he hd
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((price_zero ν β σ ε).eventually (gt_mem_nhds hd))
  exact ⟨R, fun r hr _ hn => (maximal_tail hi hm hv hs hb hn r he).trans (hR r hr).le⟩

end
end FVTail
