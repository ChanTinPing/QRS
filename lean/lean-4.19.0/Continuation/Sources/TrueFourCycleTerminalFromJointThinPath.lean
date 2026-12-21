module

public import TrueFourCycleTerminalFromPrivateForecast
public import TrueFourCycleSameMOrdinaryThinSignedPrefix
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.PrefixMixture
open scoped Classical BigOperators Topology
noncomputable section

/-- The sole path estimate in the terminal continuation is on the
original joint guard and sums the actual signed conditional drift. -/
def NativeThinSignedPathSmall (base : Offer) : Prop :=
  ∀ (r : ℕ) (δ : ℝ), 0<δ →
    Tendsto (fun n : ℕ=>prob (independentOffPrefixLaw n) (fun w=>decide
      (traceGood (offLongRootJointGuard r n) 0 (physicalCompleteGraph n) w ∧
        δ*(n:ℝ)^(3/2:ℝ)< |ordinaryNativeThinSignedPrefixSum n base w|))) atTop (𝓝 0)

theorem native_private_forecast_abs_tail_of_joint_thin_path
    (base : Offer) (hThin : NativeThinSignedPathSmall base) :
    ∀ η : ℝ,0<η→Tendsto (fun n=>prob (t4RankN n) (fun ξ=>decide
      (η*(n:ℝ)^(3/2:ℝ)≤|nativePrivateIndependentRankScore n ξ base|))) atTop (𝓝 0) := by
  let v := canonicalBFLGamma/10000
  have hv : 0<v := by norm_num [v,canonicalBFLGamma,canonicalBFLM]
  have haγ : nativeC4CutA<canonicalBFLGamma := by
    norm_num [nativeC4CutA,canonicalBFLError,canonicalBFLGamma,canonicalBFLM]
  have haε : nativeC4CutA/4≤2*sharedCutEta :=
    (by linarith only [native_c4_cut_a_pos] : nativeC4CutA/4≤nativeC4CutA).trans
      native_c4_cut_a_thin
  exact actual_private_forecast_signedC4_abs_tail_of_thin_signed_path
    native_c4_cut_a_pos haγ haε hv le_rfl base
    (fun r δ hδ=>ordinary_actual_thin_signed_path_tail_of_joint_prefix r nativeC4CutA
      base δ (hThin r δ hδ))

theorem uniformDeletion_C4_error_tail_of_joint_thin_path
    (base : Offer) (hThin : NativeThinSignedPathSmall base) :
    ∀ ε : ℝ,0<ε→Tendsto (uniformDeletionC4ErrorProbability ε) atTop (𝓝 0) :=
  uniformDeletion_C4_error_tail_of_private_forecast base
    (native_private_forecast_abs_tail_of_joint_thin_path base hThin)

theorem actual_static_fiber_mixture_tv_one_of_joint_thin_path
    {W : ℕ → Type*} [∀ n, Fintype (W n)] [∀ n, DecidableEq (W n)]
    (hInf : Tendsto (fun n=>Fintype.card (W n)) atTop atTop)
    (w : ∀ n, ↥(nativeStaticFeasibleSizes (W n)) → ℝ)
    (hw : ∀ n m, 0 ≤ w n m) (hW : ∀ n, ∑ m, w n m = 1)
    (base : Offer) (hThin : NativeThinSignedPathSmall base) :
    Tendsto (fun n=>finiteTV (actualPhysicalStaticLaw (W n))
      (nativeStaticMixtureLaw (W n) (w n) (hw n) (hW n))) atTop (𝓝 1) :=
  actual_static_fiber_mixture_tv_one_of_private_forecast hInf w hw hW base
    (native_private_forecast_abs_tail_of_joint_thin_path base hThin)

#print axioms uniformDeletion_C4_error_tail_of_joint_thin_path
#print axioms actual_static_fiber_mixture_tv_one_of_joint_thin_path
end
end JSP960.TrueFourCycle
