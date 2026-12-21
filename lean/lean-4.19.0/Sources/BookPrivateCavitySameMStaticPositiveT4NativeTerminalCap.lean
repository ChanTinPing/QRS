module

public import BookPrivateCavitySameMStaticPositiveT4NativeUpperTransfer
public import TerminalDegreeActualCaps
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Filter JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Topology Classical

theorem actual_native_degree_cap_tendsto :
    Tendsto (fun n=>weightedTest (fullWeight (t4RankN n)) (t4NativeDegreeUpperBad n)) atTop (𝓝 0) :=
  degree_cap_weightedTest_tendsto 1 (by norm_num)
    (JSP960.TerminalDegreeAdaptive.native_terminal_upper_bad_rank 1 (by norm_num))

theorem actual_static_sameM_TV_of_centered_C4_and_degree_energy
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (hReal : Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i))
      (within (fun G=>physicalCenteredC4Ratio G.1) (8/3) (1/4))) atTop (𝓝 1))
    (hBias : Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i))
      (fun G=>c4BiasWindowBad G.1)) atTop (𝓝 0)) :
    ∀ᶠ i in atTop,(999/1000:ℝ)≤nativeSameMTV (W i) :=
  actual_static_sameM_conditional_TV_bound hInf actual_native_degree_cap_tendsto hReal hBias

#print axioms actual_static_sameM_TV_of_centered_C4_and_degree_energy
end JSP960.BookPrivateCavity.SameM
