module

public import TrueFourCycleThinTerminalFromLongFresh
public import TrueFourCycleThinFreshLongSectorPath
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.RemovalProcess
open scoped Classical BigOperators Topology
noncomputable section

theorem native_thin_signed_path_small (base : Offer) :
    NativeThinSignedPathSmall base :=
  off_thin_actual_path_of_fresh_returns base (fun r=>
    off_thin_fresh_return_schedule_of_long r base (off_thin_actual_fresh_long_sector_path r base))

private def terminalC4ChartSeed : Offer := ⟨0,1,2,by decide,by decide⟩

/-- The signed four-cycle coefficient of the literal uniform
live-triangle deletion process converges to eight thirds. The
normalization reads the edge density of the realized terminal graph. -/
theorem uniformDeletion_C4_coefficient_eight_thirds :
    ∀ ε : ℝ,0<ε→Tendsto (uniformDeletionC4ErrorProbability ε) atTop (𝓝 0) :=
  uniformDeletion_C4_error_tail_of_joint_thin_path terminalC4ChartSeed
    (native_thin_signed_path_small terminalC4ChartSeed)

/-- Sample the terminal edge count, then draw uniformly from its parity-constrained static fiber. -/
theorem uniformDeletion_matched_edge_count_tv_one
    {W : ℕ → Type*} [∀ n, Fintype (W n)] [∀ n, DecidableEq (W n)]
    (hInf : Tendsto (fun n => Fintype.card (W n)) atTop atTop) :
    Tendsto (fun n => finiteTV (actualPhysicalStaticLaw (W n))
      (actualSameMCandidateLaw (W n))) atTop (𝓝 1) := by
  apply actual_static_sameM_TV_one_of_native_rank_C4 hInf
  apply native_C4_window_of_rank_error_tail
  have hPrivate := native_private_forecast_abs_tail_of_joint_thin_path terminalC4ChartSeed
    (native_thin_signed_path_small terminalC4ChartSeed)
  exact actual_rank_C4_error_tail_of_native_independent_off
    (native_independent_off_abs_tail_of_private terminalC4ChartSeed hPrivate) (1/4) (by norm_num)

/-- The literal terminal law separates from every probability
mixture of the feasible parity-constrained exact-edge-count fibers. -/
theorem uniformDeletion_same_edge_count_mixture_tv_one
    {W : ℕ → Type*} [∀ n, Fintype (W n)] [∀ n, DecidableEq (W n)]
    (hInf : Tendsto (fun n=>Fintype.card (W n)) atTop atTop)
    (w : ∀ n, ↥(nativeStaticFeasibleSizes (W n)) → ℝ)
    (hw : ∀ n m, 0 ≤ w n m) (hW : ∀ n, ∑ m, w n m = 1) :
    Tendsto (fun n=>finiteTV (actualPhysicalStaticLaw (W n))
      (nativeStaticMixtureLaw (W n) (w n) (hw n) (hW n))) atTop (𝓝 1) :=
  actual_static_fiber_mixture_tv_one_of_joint_thin_path hInf w hw hW terminalC4ChartSeed
    (native_thin_signed_path_small terminalC4ChartSeed)

#print axioms native_thin_signed_path_small
#print axioms uniformDeletion_C4_coefficient_eight_thirds
#print axioms uniformDeletion_matched_edge_count_tv_one
#print axioms uniformDeletion_same_edge_count_mixture_tv_one
end
end JSP960.TrueFourCycle
