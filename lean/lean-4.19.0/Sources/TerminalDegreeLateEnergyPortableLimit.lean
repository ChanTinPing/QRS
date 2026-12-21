module

public import TerminalDegreeLateEnergyPortableFinish
public import TerminalDegreeLateEnergyPortableRate
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive
open Finset Filter Topology CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation GlobalRankLaw Catalog FirstMoment IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical Topology
noncomputable section

theorem native_actual_terminal_degree_energy_portable_limit {a η δ : ℝ}
    (ha : 0<a) (hη : 0<η) (hη1 : η≤1/2) (haη : a≤2*η) (hδ : 57*η<δ)
    (j k : ℕ) (hj : 3≤2^(j+1)) (hSize : 1≤(2*η)*((2^j-1:ℕ):ℝ))
    (hk : 8≤((a/4)/(2*((2^(j+1):ℕ):ℝ)))*(k:ℝ)) (base : Offer)
    (hBad : Tendsto (fun n : ℕ=>prob (prefixLaw (physicalCompleteOffers n) (actualCut η n)
      (physicalCompleteGraph n)) (fun w=>decide (¬traceGood (lateDegreePortableGuard η a j n)
        0 (physicalCompleteGraph n) w))) atTop (𝓝 0))
    (hPred : Tendsto (fun n : ℕ=>prob (prefixLaw (physicalCompleteOffers n) (actualCut η n)
      (physicalCompleteGraph n)) (fun w=>decide (traceGood (lateDegreePortableGuard η a j n)
        0 (physicalCompleteGraph n) w ∧ (n:ℝ)^(3/2+δ)/4<
        terminalVectorEnergy (lateDegreePredictor n (host (physicalCompleteGraph n) w)
          (lateDegreeRootPay n base (host (physicalCompleteGraph n) w)))))) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ=>prob (nativeRankSampleLaw n)
      (fun r=>decide ((n:ℝ)^(3/2+δ)<nativeActualTerminalEnergy n r))) atTop (𝓝 0) := by
  have hδ' : 0<δ-η := by linarith
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hD := ((tendsto_rpow_neg_atTop hδ').comp hCast).const_mul 6
  have hW := (late_degree_arbitrary_cut_wedge_rate η 8 δ (32+64*t4CutErrorConstant 3) hδ
    (by linarith) (fun n=>lateDegreePortableError η a 8 2 3 n)
    (late_degree_portable_error_bound hη hη1 ha 8 (by norm_num))).const_mul 3
  have h := (hBad.add hPred).add ((hD.add hW).const_mul 4)
  simp only [mul_zero,add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n=>Finset.sum_nonneg (fun r hr=>mul_nonneg ((nativeRankSampleLaw n).weight_nonneg r hr)
     (by unfold bit; split <;> norm_num))) ?_
  filter_upwards [native_actual_terminal_degree_energy_portable_finite ha hη hη1 haη j k hj hSize hk base,
    eventually_gt_atTop (0:ℕ)] with n hFin hn
  have hx : 0<(n:ℝ) := by exact_mod_cast hn
  have hp : 0<(n:ℝ)^(3/2+δ:ℝ) := Real.rpow_pos_of_pos hx _
  refine (hFin _ hp).trans_eq ?_
  dsimp only [Function.comp_def]
  have hE : (n:ℝ)^(3/2+η)/(n:ℝ)^(3/2+δ)=(n:ℝ)^(-(δ-η)) := by
    rw [←Real.rpow_sub hx]
    congr 1
    ring
  simp only [←hE]
  ring

theorem late_degree_thin_wheel_numerics :
    let η : ℝ := 1/100000000000000000
    let a := η
    3≤2^(56+1) ∧ 1≤(2*η)*((2^56-1:ℕ):ℝ) ∧
      ∃ k : ℕ,8≤((a/4)/(2*((2^(56+1):ℕ):ℝ)))*(k:ℝ) := by
  dsimp
  refine ⟨by norm_num,by norm_num,?_⟩
  exact ⟨10^40,by norm_num⟩

#print axioms native_actual_terminal_degree_energy_portable_limit
#print axioms late_degree_thin_wheel_numerics
end
end JSP960.TerminalDegreeAdaptive
