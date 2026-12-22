module

public import TerminalDegreeLateEnergyDiagonal
public import TerminalDegreeLateEnergyWedgeRate
public import TerminalDegreeLateEnergyLiteralRank
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Finset Filter Topology CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation PrefixCompletion GlobalRankLaw Catalog FirstMoment IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical Topology
noncomputable section

def lateDegreePrefixEnergy (a : ℝ) (base : Offer) (n : ℕ) :=
  prefixValue (physicalCompleteOffers n) (t4ActualGood n a)
    (fun G=>terminalVectorEnergy (lateDegreePredictor n G (lateDegreeRootPay n base G)))
    (lowerCommonSteps n) 0 (physicalCompleteGraph n)

theorem late_degree_all_pairs_sum (q : ℝ) (n : ℕ) (G : Graph) :
    (∑ v,∑ y∈lateDegreeHostRow n G v,∑ z∈(lateDegreeHostRow n G v).erase y,lateDegreeWedgeRisk q n G v y z)≤
      lateDegreeAllWedgeRisk q n G := by
  unfold lateDegreeAllWedgeRisk
  apply sum_le_sum
  intro v _
  refine (sum_le_sum (fun y _=>sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _=>
    late_degree_actual_wedge_risk_nonneg q n G v y z))).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _=>sum_nonneg (fun z _=>
    late_degree_actual_wedge_risk_nonneg q n G v y z))

theorem late_degree_prefix_const_add_scale (T : Finset Offer) (good : ℕ→Graph→Prop)
    (f : Graph→ℝ) (H : ℕ) (g : Graph) (c r : ℝ) (hc : 0≤c) :
    prefixValue T good (fun G=>c+r*f G) H 0 g≤c+r*prefixValue T good f H 0 g := by
  simp only [prefixValue_eq_mixed_expectation,PrefixMixture.mean]
  rw [mul_sum]
  let L := prefixLaw T H g
  have h : (∑ w∈L.outcomes,L.weight w*c)=c := by rw [←sum_mul,L.total,one_mul]
  nth_rw 2 [←h]
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro w hw
  by_cases hp : traceGood good 0 g w
  · simp only [ite_eq_left hp]
    change L.weight w*(c+r*f (host g w))≤L.weight w*c+r*(L.weight w*f (host g w))
    ring_nf
    exact le_rfl
  · simp only [ite_eq_right hp,mul_zero,add_zero]
    exact mul_nonneg (L.weight_nonneg w hw) hc

set_option maxHeartbeats 900000 in
theorem native_actual_terminal_degree_energy_late_bound {a : ℝ} (ha : 0<a)
    (haγ : a<canonicalBFLGamma) (base : Offer) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,0<t →
      prob (nativeRankSampleLaw n) (fun r=>decide (t<nativeActualTerminalEnergy n r))≤
        5*(n:ℝ)^(-(8:ℝ))+2/t*(lateDegreePrefixEnergy a base n+
          6*(n:ℝ)^(3/2+sharedCutEta)+3*((n:ℝ)^3*t4CutError a 8 2 3 n)) := by
  have haη : a≤2*sharedCutEta := haγ.le.trans (by norm_num [canonicalBFLGamma,canonicalBFLM,sharedCutEta])
  filter_upwards [late_degree_actual_wedge_compare ha haη 8 (by norm_num),
    late_degree_actual_annealed_wedge_risk ha 8 (by norm_num),
    t4_eventually_cut_gate ha haγ 8 (by norm_num),eventually_ge_atTop (12:ℕ)] with n hW hRisk hBad hn
  intro t ht
  let H := lowerCommonSteps n
  let T := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let good := t4ActualGood n a
  let C := 6*(n:ℝ)^(3/2+sharedCutEta)
  let Q (G : Graph) := lateDegreePredictor n G (lateDegreeRootPay n base G)
  let B (G : Graph) := C+3*lateDegreeAllWedgeRisk 8 n G
  have hLate (G : Graph) (h : good H G) :
      PrefixMixture.mean (suffixLaw T G)
        (fun w=>∑ v,(lateDegreeActual n (suffixTerminal T G w) v-Q G v)^2)≤B G := by
    refine (late_degree_physical_suffix_energy n T G (lateDegreeRootPay n base G)
      (lateDegreeWedgeRisk 8 n G) (late_degree_rootPay_range n base G)
      (hW G h base (late_degree_thin_cut_live ha hn G h))).trans ?_
    exact add_le_add (late_degree_cut_diagonal hn G h)
      (mul_le_mul_of_nonneg_left (late_degree_all_pairs_sum 8 n G) (by norm_num))
  have hTail := native_actual_energy_late_guarded_rank n (show 0<n by omega) H good Q B t ht hLate
  dsimp only at hTail
  change prob (nativeRankSampleLaw n) (fun r=>!actualRankGate T H g good r)≤_ at hBad
  have hB := (late_degree_prefix_const_add_scale T good (lateDegreeAllWedgeRisk 8 n) H g C 3
    (by unfold C; positivity)).trans (add_le_add_right (mul_le_mul_of_nonneg_left hRisk (by norm_num)) C)
  refine hTail.trans (add_le_add hBad (mul_le_mul_of_nonneg_left (add_le_add_right hB _) (by positivity)) |>.trans_eq ?_)
  unfold lateDegreePrefixEnergy
  dsimp only [T,H,g,good,C,Q]
  ring

theorem native_actual_terminal_degree_energy_from_prefix {a δ : ℝ} (ha : 0<a)
    (haγ : a<canonicalBFLGamma) (hδ : 57*sharedCutEta<δ) (base : Offer)
    (hEarly : Tendsto (fun n : ℕ=>lateDegreePrefixEnergy a base n/(n:ℝ)^(3/2+δ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ=>prob (nativeRankSampleLaw n)
      (fun r=>decide ((n:ℝ)^(3/2+δ)<nativeActualTerminalEnergy n r))) atTop (𝓝 0) := by
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hδ' : 0<δ-sharedCutEta := by
    have : 0<sharedCutEta := by norm_num [sharedCutEta]
    linarith
  have hD := ((tendsto_rpow_neg_atTop hδ').comp hCast).const_mul 6
  have hB := ((tendsto_rpow_neg_atTop (show (0:ℝ)<8 by norm_num)).comp hCast).const_mul 5
  have ht := hB.add (((hEarly.add hD).add ((late_degree_wedge_rate ha hδ).const_mul 3)).const_mul 2)
  simp only [mul_zero,add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n=>sum_nonneg (fun r hr=>mul_nonneg ((nativeRankSampleLaw n).weight_nonneg r hr)
      (by unfold bit; split <;> norm_num))) ?_
  filter_upwards [native_actual_terminal_degree_energy_late_bound ha haγ base,eventually_ge_atTop (12:ℕ)] with n h hn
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

#print axioms native_actual_terminal_degree_energy_from_prefix
end
end JSP960.TerminalDegreeAdaptive
