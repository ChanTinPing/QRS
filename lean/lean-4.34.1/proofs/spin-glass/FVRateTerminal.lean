module

public import FVRateIndependent
@[expose] public section

/-!
# The terminal interval bound with an independent random prior

The independent prior can be unbounded. For each of the two observables
the conditional expectation is uniformly bounded over valid priors. This
allows integration over the outer probability space without a moment
hypothesis on the weights.
-/

namespace FVRate
open MeasureTheory FiniteField ChainOrder SpinChain FVTerminal
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {L s n : ℕ} {β σ : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ]

/-- Both inequalities on every nonempty interval, with the same two
replicas and disorder. The parameter mass is the smaller of the two
truncated first moments of the positive and negative parts. -/
theorem terminal_independent (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hn : 0 < n) (h : s+n ≤ L)
    (hb : 0 < β) (hs : 0 ≤ σ) (per : Bool) {p : Ω → Spin L → ℝ}
    (hp : ∀ x, Measurable (fun ω => p ω x))
    (hw : ∀ᵐ ω ∂κ, (∀ x, 0 ≤ p ω x) ∧ ∑ x, p ω x ≠ 0) :
    1 - (∫ ω, ∫ g, pair (Covariance.law (p ω) (energy per σ g) β)
      (fun w => |meanOn (site w) s n|) ∂Measure.pi (fun _ : Edge L => ν) ∂κ) ≤
    1 - (∫ ω, ∫ g, pair (Covariance.law (p ω) (energy per σ g) β)
      (fun w => meanOn (site w) s n ^ 2) ∂Measure.pi (fun _ : Edge L => ν) ∂κ) ∧
    1 - (∫ ω, ∫ g, pair (Covariance.law (p ω) (energy per σ g) β)
      (fun w => meanOn (site w) s n ^ 2) ∂Measure.pi (fun _ : Edge L => ν) ∂κ) ≤
      36 / mass ν * ((n:ℝ)^(-(1/2:ℝ)) + β⁻¹ * (n:ℝ)^(σ-1/2)) := by
  let A (f : Spin L × Spin L → ℝ) (ω : Ω) :=
    ∫ g, pair (gibbs per β σ (p ω) g) f ∂iid ν (Edge L)
  have ha (f : Spin L × Spin L → ℝ) : Integrable (A f) κ := by
    refine .of_bound (observable_measurable ν per β σ hp f).aestronglyMeasurable
      (∑ w, |f w|) ?_
    filter_upwards [hw] with ω hω
    have hbound (g : Draw L) : ‖pair (gibbs per β σ (p ω) g) f‖ ≤ ∑ w, |f w| := by
      rw [Real.norm_eq_abs]
      exact pair_int.pair_bound hω.1 hω.2 f g
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ hbound)).trans (by simp)
  let F (w : Spin L × Spin L) := meanOn (site w) s n ^ 2
  let G (w : Spin L × Spin L) := |meanOn (site w) s n|
  let c := 36 / mass ν * ((n:ℝ)^(-(1/2:ℝ)) + β⁻¹ * (n:ℝ)^(σ-1/2))
  constructor
  · exact sub_le_sub_left (integral_mono_ae (ha F) (ha G) (hw.mono fun _ hω =>
      sq_le_abs hω.1 hω.2 h hn)) 1
  · have hc : ∀ᵐ ω ∂κ, 1 - c ≤ A F ω := hw.mono fun ω hω =>
      sub_le_comm.mp (terminal_sq (mass_pos hi hm hv) hn h hb hs per (p ω) hω.1 hω.2)
    have ht := integral_mono_ae (integrable_const (1-c)) (ha F) hc
    rw [integral_const,probReal_univ,one_smul] at ht
    exact sub_le_comm.mp ht

end
end FVRate
