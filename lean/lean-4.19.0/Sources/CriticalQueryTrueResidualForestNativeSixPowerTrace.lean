module

public import CriticalQueryTrueResidualForestNativeSixFin
public import CriticalQueryTrueResidualForestT4SixPower
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical Topology
noncomputable section

def forestSixTraceRateConstant : ℝ :=
  forestT4RateConstant+16*((sixPatternPool.erase id).card:ℝ)

set_option maxHeartbeats 600000 in
theorem forest_native_main_cycle_mean_upper_power :
    ∀ᶠ n : ℕ in atTop,forestNativeTemplateMean n id≤
      ((n:ℝ)*t4Nominal n)^6*(1+forestT4RateConstant*(n:ℝ)^(-forestT4RateExponent)) := by
  classical
  filter_upwards [t4_six_upper_power,eventually_ge_atTop (1:ℕ)] with n hn hn1
  let q := t4Nominal n
  let z := (1+forestT4RateConstant*(n:ℝ)^(-forestT4RateExponent))
  have hq : 0<q := forest_t4_nominal_pos n (by omega)
  have hz : 0≤z := by unfold z; exact add_nonneg zero_le_one (mul_nonneg forestT4RateConstant_nonneg (by positivity))
  have hLoop : ∀ i : Fin 6,id i≠id (i+1) := by decide
  have hQ (f : ForestSixBoundedEmbed n id) :
      t4OriginalPositive n (forestSixSupport f)≤q^6*z := by
    let f' := forestSixEmbedLabels f
    have hinj : Function.Injective f' := fun a b h=>congrArg Subtype.val (f.injective (Fin.ext h))
    have h := hn (forestC6Support f') (forest_C6_support_card f' hinj)
      (forest_C6_support_complete n f' hinj (fun i=>(f (sixPatternAt id i)).isLt))
      (forest_C6_support_no_triangle f' hinj) f' (forest_C6_support_endpoints f')
    rw [mul_comm]
    exact (div_le_iff₀ (pow_pos hq _)).mp h
  have hc : Fintype.card (ForestSixBoundedEmbed n id)=n.descFactorial 6 := by
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe]
    simp [sixPatternVertices]
  have hh := sum_le_sum (s:=(univ:Finset (ForestSixBoundedEmbed n id))) (fun f _=>hQ f)
  rw [sum_const,nsmul_eq_mul,card_univ,hc,←mul_assoc] at hh
  have hN : (n.descFactorial 6:ℝ)≤(n:ℝ)^6 := by exact_mod_cast Nat.descFactorial_le_pow n 6
  rw [forest_native_template_mean_sum n id hLoop,mul_pow]
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN (pow_nonneg hq.le _)) hz)

set_option maxHeartbeats 600000 in
theorem forest_native_six_trace_upper_power :
    ∀ᶠ n : ℕ in atTop,forestNativeSixTraceMean n≤
      ((n:ℝ)*t4Nominal n)^6*(1+forestSixTraceRateConstant*(n:ℝ)^(-forestT4RateExponent)) := by
  classical
  have hR : ∀ᶠ n : ℕ in atTop,∀ c∈sixPatternPool,
      (∀ i,c i≠c (i+1)) →
      2*(sixPatternVertices c).card≤(sixPatternEdges c).card+5 →
      forestNativeTemplateMean n c≤2*(n:ℝ)^(5/2:ℝ) := by
    apply (eventually_all_finset _).mpr
    intro c _
    by_cases hL : ∀ i,c i≠c (i+1)
    · by_cases hK : 2*(sixPatternVertices c).card≤(sixPatternEdges c).card+5
      · exact (forest_native_repeat_template_mean c hL hK).mono (fun _ h _ _=>h)
      · exact Filter.Eventually.of_forall (fun _ _ h=>False.elim (hK h))
    · exact Filter.Eventually.of_forall (fun _ h _=>False.elim (hL h))
  filter_upwards [forest_native_main_cycle_mean_upper_power,hR,eventually_ge_atTop (1:ℕ)] with n hM hOther hn
  let q := t4Nominal n
  let D := actualRankLaw (physicalCompleteOffers n)
  let G := fun r=>forestNativeGraph (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r)
  let t := (n:ℝ)^(-forestT4RateExponent)
  let c := (sixPatternPool.erase id).card
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hg (d : Fin 6→Fin 6) (hd : d∈sixPatternPool) : ∀ i,d i≠d (i+1) :=
    (mem_filter.mp hd : d∈(univ:Finset (Fin 6→Fin 6))∧sixPatternEligible d).2.2.2
  have hB := forest_sixth_expected_template_budget D.outcomes D.weight G (range n)
    (((n:ℝ)*q)^6*(1+forestT4RateConstant*t)) (2*(n:ℝ)^(5/2:ℝ))
    hM (fun d hd _ hRank=>hOther d hd (hg d hd) hRank) (by positivity)
  change forestNativeSixTraceMean n≤_ at hB
  rw [forest_t4_nominal_degree_six n (by omega)] at hB ⊢
  have hPow : (n:ℝ)^(5/2:ℝ)=(n:ℝ)^3*(n:ℝ)^(-(1/2:ℝ)) := by
    rw [←Real.rpow_natCast,←Real.rpow_add hn0]
    norm_num
  have hh : (n:ℝ)^(-(1/2:ℝ))≤t := Real.rpow_le_rpow_of_exponent_le hn'
    (by norm_num [forestT4RateExponent,canonicalBFLGamma,canonicalBFLM])
  rw [hPow] at hB
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by positivity : 0≤(n:ℝ)^3))
    (by positivity : 0≤(c:ℝ)*2)
  unfold forestSixTraceRateConstant
  change forestNativeSixTraceMean n≤(n:ℝ)^3/8*(1+forestT4RateConstant*t)+(c:ℝ)*(2*((n:ℝ)^3*(n:ℝ)^(-(1/2:ℝ)))) at hB
  nlinarith only [hB,he]

theorem forest_terminal_sample_host_six_power_mean :
    ∀ᶠ n : ℕ in atTop,
      let D := actualRankLaw (physicalCompleteOffers n)
      forestExpect D.outcomes D.weight (fun r=>
        forestClosedSixMass (univ:Finset (Fin n)) (forestAdjMatrix (terminalSampleHost n r)))≤
          ((n:ℝ)*t4Nominal n)^6*(1+forestSixTraceRateConstant*(n:ℝ)^(-forestT4RateExponent)) := by
  filter_upwards [forest_native_six_trace_upper_power] with n hn
  dsimp only
  simp_rw [forest_terminal_sample_host_six]
  exact hn

end
end JSP960.CriticalQuery.FixedSample
