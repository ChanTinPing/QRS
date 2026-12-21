module

public import CriticalQueryTrueResidualForestNativeSixAsym
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical Topology
noncomputable section

def forestNativeSixTraceMean (n : ℕ) : ℝ :=
  let T := physicalCompleteOffers n
  let G := physicalCompleteGraph n
  let D := actualRankLaw T
  forestExpect D.outcomes D.weight (fun r=>
    forestClosedSixMass (range n) (forestAdjMatrix (forestNativeGraph (actualRankTerminal T G r))))

set_option maxHeartbeats 600000 in
theorem forest_native_six_trace_moment (τ : ℝ) (hτ : 0<τ) :
    ∀ᶠ n : ℕ in atTop,
      forestNativeSixTraceMean n≤
        ((n:ℝ)*t4Nominal n)^6*(1+τ)+2*((sixPatternPool.erase id).card:ℝ)*(n:ℝ)^(5/2:ℝ) := by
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
  filter_upwards [forest_native_main_cycle_mean τ hτ,hR] with n hM hOther
  let q := t4Nominal n
  let D := actualRankLaw (physicalCompleteOffers n)
  let G := fun r=>forestNativeGraph (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r)
  have hN : (n.descFactorial 6:ℝ)≤(n:ℝ)^6 := by exact_mod_cast Nat.descFactorial_le_pow n 6
  have hC : forestNativeTemplateMean n id≤((n:ℝ)*q)^6*(1+τ) := by
    refine hM.2.trans ?_
    rw [mul_pow]
    have hpos : 0≤q^6 := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN hpos) (by positivity)
  have hg (c : Fin 6→Fin 6) (hc : c∈sixPatternPool) : ∀ i,c i≠c (i+1) := (mem_filter.mp hc : c∈(univ:Finset (Fin 6→Fin 6))∧sixPatternEligible c).2.2.2
  have hB := forest_sixth_expected_template_budget D.outcomes D.weight G (range n)
    (((n:ℝ)*q)^6*(1+τ)) (2*(n:ℝ)^(5/2:ℝ))
    hC (fun c hc _ hRank=>hOther c hc (hg c hc) hRank) (by positivity)
  exact hB.trans_eq (by ring)

theorem forest_t4_nominal_degree_six (n : ℕ) (hn : 0<n) :
    ((n:ℝ)*t4Nominal n)^6=(n:ℝ)^3/8 := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hS : Real.sqrt (2*(n:ℝ))≠0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  unfold t4Nominal
  calc
    _ = (((n:ℝ)*(Real.sqrt (2*(n:ℝ)))⁻¹)^2)^3 := by rw [←pow_mul]
    _ = _ := by
      rw [mul_pow,inv_pow,Real.sq_sqrt (by positivity)]
      field_simp [hn0.ne']
      ring

theorem forest_native_six_trace_upper_relative (τ : ℝ) (hτ : 0<τ) :
    ∀ᶠ n : ℕ in atTop,forestNativeSixTraceMean n≤((n:ℝ)*t4Nominal n)^6*(1+τ) := by
  have hT := forest_native_six_trace_moment (τ/2) (by positivity)
  let c := (sixPatternPool.erase id).card
  have hc : 0≤(c:ℝ) := Nat.cast_nonneg _
  have hR := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/2 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (2*(c:ℝ))
  simp only [mul_zero] at hR
  have hEv := hR.eventually (Iio_mem_nhds (show (0:ℝ)<τ/16 by positivity))
  filter_upwards [hT,hEv,eventually_ge_atTop (1:ℕ)] with n ht he hn
  have hn0 : 0<n := by omega
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn0
  rw [forest_t4_nominal_degree_six n hn0] at ht ⊢
  change 2*(c:ℝ)*(n:ℝ)^(-(1/2:ℝ))<τ/16 at he
  have hPow : (n:ℝ)^(5/2:ℝ)=(n:ℝ)^3*(n:ℝ)^(-(1/2:ℝ)) := by
    rw [←Real.rpow_natCast,←Real.rpow_add hn']
    norm_num
  rw [hPow] at ht
  have hE := mul_le_mul_of_nonneg_left he.le (pow_nonneg hn'.le 3)
  change forestNativeSixTraceMean n≤(n:ℝ)^3/8*(1+τ/2)+2*(c:ℝ)*((n:ℝ)^3*(n:ℝ)^(-(1/2:ℝ))) at ht
  nlinarith only [ht,hE]

end
end JSP960.CriticalQuery.FixedSample

