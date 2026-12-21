module

public import TerminalDegreeLateEnergyThinSameMFinish
public import TerminalDegreeLateEnergyPortableT4NativeColor
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Topology JSP960.CriticalQuery.FixedSample JSP960.CodegreeMomentAssembly
open JSP960.TerminalDegreeAdaptive
open scoped Topology Classical
noncomputable section

theorem degree_energy_exact_thin_rank_tail
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    : Tendsto (fun i=>prob (t4RankN (Fintype.card (W i)+2)) (degreeEnergyCarrierBad (W i) lateDegreeThinDelta))
      atTop (𝓝 0) := by
  let N (i : ℕ) := Fintype.card (W i)+2
  have hN : Tendsto N atTop atTop := (tendsto_add_atTop_nat 2).comp hInf
  have hU := (degree_gate_thin_actual_terminal_energy ⟨0,1,2,by decide,by decide⟩).comp hN
  apply hU.congr
  intro i
  change prob (nativeRankSampleLaw (N i)) _ = prob (t4RankN (N i)) _
  change prob (t4RankN (N i)) _ = prob (t4RankN (N i)) _
  apply congrArg (prob (t4RankN (N i)))
  funext r
  have hn : (0:ℝ)<N i := by dsimp [N]; positivity
  have hPow : (Real.sqrt (N i:ℝ))^3*(N i:ℝ)^lateDegreeThinDelta=
      (N i:ℝ)^(3/2+lateDegreeThinDelta) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn]
    congr 1
    push_cast
    ring
  unfold degreeEnergyCarrierBad
  change decide ((N i:ℝ)^(3/2+lateDegreeThinDelta)<nativeActualTerminalEnergy (N i) r) =
    decide ((Real.sqrt (N i:ℝ))^3*(N i:ℝ)^lateDegreeThinDelta<degreeEnergy (physicalStaticRankCarrier (W i) r).1)
  rw [hPow,native_terminal_degree_energy_is_carrier]


theorem actual_static_sameM_TV_one_of_true_C4
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (hC4 : Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i))
      (within (fun G=>physicalCenteredC4Ratio G.1) (8/3) (1/4))) atTop (𝓝 1)) :
    Tendsto (fun i=>nativeSameMTV (W i)) atTop (𝓝 1) := by
  refine nativeSameM_TV_one_from_C4_windows hC4
    (actual_static_unrestricted_color_limit hInf
      (actual_static_global_gate_of_native_degree hInf actual_native_degree_cap_tendsto)) ?_
  exact degree_energy_bias_from_true_energy hInf lateDegreeThinDelta
    (by norm_num [lateDegreeThinDelta,degreeEnergySpectralExponent,forestTerminalHoleBeta,
      t4SingleRateExponent,t4FixedRateA,canonicalBFLGamma,canonicalBFLM])
    (by norm_num [lateDegreeThinDelta]) (degree_energy_exact_thin_rank_tail hInf)

#print axioms actual_static_sameM_TV_one_of_true_C4
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
