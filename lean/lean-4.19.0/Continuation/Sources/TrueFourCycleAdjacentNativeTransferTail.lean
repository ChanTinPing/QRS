module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleAdjacentNativeRoster
@[expose] public section

/-! The actual open-wedge transfer error is negligible at (n^{3/2})
on the original accepted-prefix draw, not merely on one fixed label
or after conditioning on the good source. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Filter Real
open scoped BigOperators Topology
noncomputable section
local instance (n : ℕ) : Fintype (AdjacentWedgeKey n) := by
  unfold AdjacentWedgeKey
  exact Fintype.ofFinite _

def nativeOpenWedgeTransferError
    (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  ∑ w : AdjacentWedgeKey n,|nativeAdjacentTrueByKey w h-nativeAdjacentEffectiveByKey w h|

theorem finite_mean_threshold_bound {W : Type*} (Q : OutcomeLaw W)
    (f : W→ℝ) (hf : ∀ w,0≤f w) (r : ℝ) (hr : 0<r) :
    prob Q (fun w=>decide (r≤f w)) ≤ mean Q f/r := by
  apply (le_div_iff₀ hr).mpr
  unfold prob mean
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun w hw=>?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Q.weight_nonneg w hw)
  by_cases h : r≤f w
  · simp [bit,h]
  · simpa [bit,h] using hf w

theorem native_open_wedge_transfer_error_tendsto (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n : ℕ=>prob (prefixLaw (physicalCompleteOffers n)
      (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun h=>decide (ε*(n:ℝ)^(3/2:ℝ)≤nativeOpenWedgeTransferError n h))) atTop (𝓝 0) := by
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/4 by norm_num)).comp hCast).const_mul (24:ℝ)
  have h2 := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/2 by norm_num)).comp hCast).const_mul (6:ℝ)
  have hLim := (h1.add h2).div_const ε
  simp only [mul_zero,add_zero,zero_div] at hLim
  refine squeeze_zero' (Eventually.of_forall (fun n=>?_)) ?_ hLim
  · unfold prob
    exact Finset.sum_nonneg fun h hh=>mul_nonneg ((prefixLaw _ _ _).weight_nonneg h hh)
      (by unfold bit; split <;> norm_num)
  filter_upwards [eventually_native_adjacent_roster_annealed,eventually_ge_atTop (1:ℕ)] with n hA hn
  let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hr : 0<ε*(n:ℝ)^(3/2:ℝ) := by positivity
  have h0 : ∀ h,0≤nativeOpenWedgeTransferError n h := fun h=>
    Finset.sum_nonneg fun _ _=>abs_nonneg _
  refine (finite_mean_threshold_bound Q _ h0 _ hr).trans ?_
  have hB := div_le_div_of_nonneg_right hA hr.le
  refine hB.trans_eq ?_
  rw [mul_comm ε,←div_div,add_div,mul_div_assoc,mul_div_assoc,
    ←Real.rpow_sub hN,show (n:ℝ)/(n:ℝ)^(3/2:ℝ)=(n:ℝ)^((1:ℝ)-3/2) by rw [Real.rpow_sub hN,Real.rpow_one]]
  norm_num

end
end JSP960.TrueFourCycle
