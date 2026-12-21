module

public import BookPrivateCavitySameMStaticPositiveT4NativeFiniteColor
public import BookPrivateCavitySameMStaticPositiveT4NativeMaxDegree
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Filter JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Topology Classical

set_option maxHeartbeats 600000 in
theorem actual_static_sameM_conditional_TV_bound
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (hMax : Tendsto (fun n=>weightedTest (fullWeight (t4RankN n))
      (t4NativeDegreeUpperBad n)) atTop (𝓝 0))
    (hReal : Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i))
      (within (fun G=>physicalCenteredC4Ratio G.1) (8/3) (1/4))) atTop (𝓝 1))
    (hBias : Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i))
      (fun G=>c4BiasWindowBad G.1)) atTop (𝓝 0)) :
    ∀ᶠ i in atTop,(999/1000:ℝ)≤nativeSameMTV (W i) := by
  classical
  have hMain := actual_static_global_gate_of_native_degree hInf hMax
  have hColor := actual_static_finite_color_budget hInf hMain
  filter_upwards [hColor,hReal.eventually (Ioi_mem_nhds (by norm_num : (1-1/3000:ℝ)<1)),
    hBias.eventually_lt_const (by norm_num : (0:ℝ)<1/3000)] with i hC hR hB
  have h := nativeSameM_overlap_le_C4_windows (W i)
  dsimp only at h
  rw [weightedTest_complement_law _ (actualPhysicalStaticMass_total (W i))] at h
  rw [nativeSameMTV_eq_common]
  linarith only [hC,hR,hB,h]

end JSP960.BookPrivateCavity.SameM
