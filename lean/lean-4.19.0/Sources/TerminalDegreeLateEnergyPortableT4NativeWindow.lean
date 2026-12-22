module

public import BookPrivateCavitySameMStaticPositiveT4NativeFiniteWindow
public import TerminalDegreeLateEnergyPortableT4NativeCycle
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Filter Reservoir
open scoped BigOperators Topology
noncomputable section

set_option maxHeartbeats 2200000
theorem actual_static_six_keep_tends_zero_portable
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (hMain : Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i))
      (fun G=> !staticGlobalMainGateB G)) atTop (𝓝 0))
    (L : ℕ)  :
    Tendsto (fun i=>weightedTest (staticCommonMass (actualPhysicalStaticMass (W i)))
      (fun G=> !t4ActualSixKeep L G)) atTop (𝓝 0) := by
  classical
  let P (i : ℕ) := actualPhysicalStaticMass (W i)
  let hP (i : ℕ) := actualPhysicalStaticMass_nonneg (W i)
  have hInf' : Tendsto (fun i=>(Fintype.card (W i):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hInf
  have h61 := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<61)).comp hInf').const_mul
    (4*(4*(200*Real.exp 4)*(13/10)))
  have h1 := hInf'.const_div_atTop (4*(200*Real.exp 4)*forestMomentConst 384)
  have h32 := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/2)).comp hInf').const_mul
    (16*(200*Real.exp 4)*singleSeedMomentConst 128)
  have h16 := (((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).comp hInf').const_div_atTop 2).const_mul
    ((Finset.Icc 3 (2*L+2)).card:ℝ)
  have hCode := actualPhysicalStaticMass_codegree_gate hInf L
  have hSpec := actual_static_trace_six_gate hInf
  have hh := (((((hMain.add h61).add h1).add h32).add hCode).add h16).add hSpec
  simp only [mul_zero,add_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards with i
    exact Finset.sum_nonneg (fun G _=>by
      split
      · exact le_min (hP i G) (uniformMatchingSection_nonneg staticGraphEdgeCount _ (hP i) _)
      · exact le_rfl)
  · have hCy := t4_actual_carrier_cycles_fixed_cap_portable hInf (2*L+2)
    filter_upwards [fullKeep_loss_eventually hInf' P hP (fun i=>(actualPhysicalStaticMass_total _).le)
      L 2 (by norm_num) hCy] with i hi
    simpa only [neg_div, P, Function.comp_def] using
      (t4ActualSixKeep_loss L (P i) (hP i)).trans (add_le_add_left hi _)

end
end JSP960.BookPrivateCavity.SameM
