module

public import ERChartCut
@[expose] public section

/-! The star count and the calibrated input law vary together.
The Poisson envelope permits both limits in the same subsequence. -/
noncomputable section
namespace Response.ERLower.Chart
open MeasureTheory Filter Finset Response.ER QRSColour Macro
open scoped Classical Topology

variable {k l : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k)

theorem scaled_limit {ρ : ℕ → ℕ} (big : Tendsto ρ atTop atTop)
    {μ : ℕ → ProbabilityMeasure (T k)} {ν : ProbabilityMeasure (T k)}
    (lim : Tendsto μ atTop (𝓝 ν)) :
    Tendsto (fun n => d * clipped hd hk (ρ n) (μ n)) atTop (𝓝 (2 * value hk d ν)) := by
  let a (n j : ℕ) := if j ≤ ρ n+1 then poissonMass d j * star hk j (μ n) else 0
  have point (j : ℕ) :
      Tendsto (fun n => a n j) atTop (𝓝 (poissonMass d j * star hk j ν)) := by
    refine (((star_cont hk j).continuousAt.tendsto.comp lim).const_mul (poissonMass d j)).congr' ?_
    filter_upwards [big.eventually (eventually_ge_atTop j)] with n hi
    simp [a,show j ≤ ρ n+1 by omega]
  have bd (n j : ℕ) : ‖a n j‖ ≤ poissonMass d j * (2*(4:ℝ)^j) := by
    have p := mass_nonneg hd.le j
    unfold a
    split
    · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg p]
      exact mul_le_mul_of_nonneg_left (star_bound hk _ _) p
    rw [norm_zero]
    positivity
  have sum := tendsto_tsum_of_dominated_convergence (star_summable hd)
    point (Eventually.of_forall bd)
  have base := sum.div ((normalizer_tendsto hd).comp big) one_ne_zero
  have edge := ((edge_cont hk).continuousAt.tendsto.comp lim).const_mul d
  have h := (base.const_mul 2).sub edge
  simp only [div_one] at h
  unfold value
  rw [mul_sub,← mul_assoc (2:ℝ) (d/2),show 2*(d/2)=d by ring]
  exact h.congr fun n => (clip_scale hd hk _ _).symm

theorem uniform_clip {P : ℕ → ER.Law} {Q : ER.Law}
    (lim : Tendsto P atTop (𝓝 Q))
    (sign : ∀ μ, Balanced Q μ → value hk d μ ≤ 0) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ μ, Balanced (P l) μ → clipped hd hk l μ ≤ ε := by
  by_contra! bad
  have witness : ∀ n : ℕ, ∃ l ≥ n, ∃ μ, Balanced (P l) μ ∧ ε < clipped hd hk l μ := by
    intro n
    obtain ⟨l,h,hl⟩ := (bad.and_eventually (eventually_ge_atTop n)).exists
    exact ⟨l,hl,h⟩
  choose L ge μ good low using witness
  obtain ⟨ν,_,φ,inc,hφ⟩ := isCompact_univ.tendsto_subseq (x:=μ) (fun _ => Set.mem_univ _)
  have large : Tendsto (L ∘ φ) atTop atTop :=
    (tendsto_atTop_mono ge tendsto_id).comp inc.tendsto_atTop
  have bal := balanced_limit (lim.comp large) hφ (Eventually.of_forall fun i => good (φ i))
  have high := ge_of_tendsto (scaled_limit hd hk large hφ)
    (Eventually.of_forall fun i => mul_le_mul_of_nonneg_left (low (φ i)).le hd.le)
  linarith [mul_pos hd he,sign ν bal]

#print axioms uniform_clip
end Response.ERLower.Chart
