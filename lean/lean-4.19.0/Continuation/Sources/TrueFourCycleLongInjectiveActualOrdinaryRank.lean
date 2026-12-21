module

public import TrueFourCycleLongInjectiveActualOrdinaryMembership
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter JSP960.BookSingleSurvival.RankPermutation JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.JointRankLaw
open JSP960.CodegreeMomentAssembly JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology
noncomputable section

/-- Same finite experiment as the original rank-driven deletion,
not a rank sample conditioned on a surrogate host. This remains the
positive-common-birth ordinary long injective sector alone; the full
ordinary baseline, forecast recenter, and cycle restoration are not
part of this statement. -/
theorem native_ordinary_positive_trunk_long_nominal_rank_lower_tail (base : Offer) :
    ∃ L₀ : ℕ,∀ L≥L₀,∃ D : ℕ→ℕ→ℕ,∀ depth : ℕ→ℕ→ℕ,(∀ N i,D N i≤depth N i) →
      ∀ ε : ℝ,0<ε →
      Tendsto (fun N=>prob (actualRankLaw (physicalCompleteOffers N)) (fun r=>decide
        (longInjectiveNativeWideAcceptedDebt N 0 L base (depth N)
          (fun _=>offShortReleaseActualGradient N base)
          (acceptedTrace (lowerCommonSteps N) (scan (physicalCompleteGraph N) (rankList r)).2) <
          -(ε*(N:ℝ)^(3/2:ℝ))))) atTop (𝓝 0) := by
  obtain ⟨L₀,hL⟩ := native_ordinary_positive_trunk_long_nominal_lower_tail base
  refine ⟨L₀,?_⟩
  intro L hL'
  obtain ⟨D,hD⟩ := hL L hL'
  refine ⟨D,?_⟩
  intro depth hd ε hε
  refine (hD depth hd ε hε).congr' (Filter.Eventually.of_forall (fun N=>?_))
  exact (rank_accepted_prefix_probability (physicalCompleteOffers N) (lowerCommonSteps N)
    (physicalCompleteGraph N) (completeInitial_nodup N) (fun w=>decide
      (longInjectiveNativeWideAcceptedDebt N 0 L base (depth N)
        (fun _=>offShortReleaseActualGradient N base) w < -(ε*(N:ℝ)^(3/2:ℝ))))).symm
#print axioms native_ordinary_positive_trunk_long_nominal_rank_lower_tail
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
