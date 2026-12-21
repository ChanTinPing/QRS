module

public import TerminalDegreeLateEnergyPrefixTail
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Filter Topology CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival.Timeline
open scoped Classical Topology
noncomputable section

theorem native_actual_terminal_degree_energy_tendsto_from_prefix_tail {a δ : ℝ} (ha : 0<a)
    (haγ : a<canonicalBFLGamma) (hδ : 57*sharedCutEta<δ) (base : Offer)
    (hEarly : Tendsto (fun n : ℕ=>lateDegreeNativePrefixTail a base n ((n:ℝ)^(3/2+δ)/4)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ=>prob (nativeRankSampleLaw n)
      (fun r=>decide ((n:ℝ)^(3/2+δ)<nativeActualTerminalEnergy n r))) atTop (𝓝 0) := by
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hδ' : 0<δ-sharedCutEta := by
    have : 0<sharedCutEta := by norm_num [sharedCutEta]
    linarith
  have hD := ((tendsto_rpow_neg_atTop hδ').comp hCast).const_mul 6
  have hB := ((tendsto_rpow_neg_atTop (show (0:ℝ)<8 by norm_num)).comp hCast).const_mul 5
  have ht := (hB.add hEarly).add ((hD.add ((late_degree_wedge_rate ha hδ).const_mul 3)).const_mul 4)
  simp only [mul_zero,add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n=>Finset.sum_nonneg (fun r hr=>mul_nonneg ((nativeRankSampleLaw n).weight_nonneg r hr)
      (by unfold bit; split <;> norm_num))) ?_
  filter_upwards [native_actual_terminal_degree_energy_from_prefix_tail_bound ha haγ base,
    eventually_ge_atTop (12:ℕ)] with n h hn
  have hx : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hp : 0<(n:ℝ)^(3/2+δ) := Real.rpow_pos_of_pos hx _
  refine (h _ hp).trans_eq ?_
  dsimp only [Function.comp_def]
  have hE : (n:ℝ)^(3/2+sharedCutEta)/(n:ℝ)^(3/2+δ)=(n:ℝ)^(-(δ-sharedCutEta)) := by
    rw [←Real.rpow_sub hx]
    congr 1
    ring
  simp only [←hE]
  ring

theorem native_tuned_0795_energy_bad_from_high_prob_prefix {a : ℝ} (ha : 0<a) (haγ : a<canonicalBFLGamma)
    (base : Offer)
    (hEarly : Tendsto (fun n : ℕ=>lateDegreeNativePrefixTail a base n ((n:ℝ)^((3:ℝ)/2+1/40960)/4))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ=>prob (nativeRankSampleLaw n) (nativeTunedEnergyBad (159/200) n)) atTop (𝓝 0) := by
  have hδ : 57*sharedCutEta<(1:ℝ)/40960 := by norm_num [sharedCutEta]
  have h := native_actual_terminal_degree_energy_tendsto_from_prefix_tail ha haγ hδ base hEarly
  convert h using 1
  funext n
  apply congrArg (prob (nativeRankSampleLaw n))
  funext z
  apply Bool.eq_iff_iff.mpr
  have hE : (√(n:ℝ))^(3+nativeCriticalEnergyTolerance (159/200)/4)=(n:ℝ)^((3:ℝ)/2+1/40960) := by
    have hn0 : 0≤(n:ℝ) := by positivity
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hn0]
    congr 1
    norm_num [nativeCriticalEnergyTolerance,min_def]
  rw [nativeTunedEnergyBad,t4ClassicalBit_iff,decide_eq_true_eq,hE]

#print axioms native_tuned_0795_energy_bad_from_high_prob_prefix
end
end JSP960.TerminalDegreeAdaptive
