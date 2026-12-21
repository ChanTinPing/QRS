module

public import TrueFourCycleIndependentOffShortActualReleaseGradient
public import TrueFourCycleIndependentOffShortActualReciprocalBudgetSmall
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators Topology
noncomputable section

/-- The log-mass comparison uses the actual integer endpoint and the
real complete graph edge count, not a smoothed clock-grid. -/
theorem off_short_release_actual_harmonic_grid :
    ∀ᶠ N : ℕ in atTop,
      1≤lowerCommonM₀ N-3*(lowerCommonSteps N:ℝ) ∧ lowerCommonM₀ N≤(N:ℝ)^2 := by
  filter_upwards [eventually_ge_atTop (12:ℕ)] with N hN
  have hn : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  obtain ⟨hm,_,_⟩ := integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le
    (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hN
  refine ⟨(Real.one_le_rpow hn (by norm_num [sharedCutEta])).trans hm,?_⟩
  unfold lowerCommonM₀
  exact_mod_cast Nat.choose_le_pow N 2

/-- The residual target for the fixed accepted step envelope: once
the actual normalized pointwise cost is paid, no further summation
or probability hypothesis is required for the hSum of 4d2037d4. -/
theorem off_short_release_actual_harmonic_budget (cost : ℕ→ℕ→ℝ) (C : ℝ) (hC : 0≤C)
    (hPrice : ∀ᶠ N : ℕ in atTop,∀ i∈range (lowerCommonSteps N),
      0≤cost N i ∧
      cost N i/(N:ℝ)^(3/2:ℝ)≤(3/(lowerCommonM₀ N-3*(i:ℝ)))*
        (C*(N:ℝ)^(-offShortReleaseGamma))) :
    Tendsto (fun N=>(∑ i∈range (lowerCommonSteps N),cost N i)/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) :=
  off_short_true_reciprocal_weighted_budget_small lowerCommonSteps lowerCommonM₀ cost
    offShortReleaseGamma C off_short_release_exponents.2.1 hC
    off_short_release_actual_harmonic_grid hPrice

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
