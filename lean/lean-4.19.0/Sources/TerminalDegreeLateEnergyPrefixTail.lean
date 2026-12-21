module

public import TerminalDegreeLateEnergyTruncated
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Finset Filter Topology CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation PrefixCompletion GlobalRankLaw Catalog FirstMoment IntegerCut JointRankLaw RankPermutation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical Topology
noncomputable section

def lateDegreeNativePrefixTail (a : ℝ) (base : Offer) (n : ℕ) (t : ℝ) :=
  let g := physicalCompleteGraph n
  let H := lowerCommonSteps n
  prob (nativeRankSampleLaw n) (fun r=>
    let w := acceptedTrace H (scan g (rankList r)).2
    decide (traceGood (t4ActualGood n a) 0 g w ∧
      t<terminalVectorEnergy (lateDegreePredictor n (host g w) (lateDegreeRootPay n base (host g w)))))

private theorem late_degree_real_congr_tail {n : ℕ} {G H : SimpleGraph (Fin n)}
    [dg : DecidableRel G.Adj] [dh : DecidableRel H.Adj] (h : G=H) (v : Fin n) :
    @degreeReal _ _ G dg v=@degreeReal _ _ H dh v := by
  subst H
  have hI : dg=dh := Subsingleton.elim _ _
  rw [hI]

private theorem late_degree_terminal_eq_ranks (n : ℕ) (t : ℝ) :
    let T := physicalCompleteOffers n
    let H := lowerCommonSteps n
    let g := physicalCompleteGraph n
    prob (nativeRankSampleLaw n) (fun r=>decide (t<nativeActualTerminalEnergy n r))=
      prob (mixedLaw T H g) (fun w=>decide (t<terminalVectorEnergy
        (lateDegreeActual n (suffixTerminal T (host g w.1) w.2)))) := by
  intro T H g
  rw [mixed_terminal_probability_eq_one_rank T H g (completeInitial_nodup n)
    (fun G=>decide (t<terminalVectorEnergy (lateDegreeActual n G))) (Fintype.equivFin (OfferType T.toList)).symm]
  change prob (nativeRankSampleLaw n) _=prob (nativeRankSampleLaw n) _
  apply congrArg (prob (nativeRankSampleLaw n))
  funext r
  rw [terminal_energy_real_host]
  apply congrArg (fun f=>decide (t<terminalVectorEnergy f))
  funext v
  exact (late_degree_real_congr_tail (degree_energy_terminal_host_eq n r) v).trans
    (late_degree_actual_eq_literal n _ v).symm

set_option maxHeartbeats 1200000 in
theorem native_actual_terminal_degree_energy_from_prefix_tail_bound {a : ℝ} (ha : 0<a)
    (haγ : a<canonicalBFLGamma) (base : Offer) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,0<t →
      prob (nativeRankSampleLaw n) (fun r=>decide (t<nativeActualTerminalEnergy n r))≤
        5*(n:ℝ)^(-(8:ℝ))+lateDegreeNativePrefixTail a base n (t/4) +4/t*(
          6*(n:ℝ)^(3/2+sharedCutEta)+3*((n:ℝ)^3*t4CutError a 8 2 3 n)) := by
  have haη : a≤2*sharedCutEta := haγ.le.trans (by norm_num [canonicalBFLGamma,canonicalBFLM,sharedCutEta])
  filter_upwards [late_degree_actual_wedge_compare ha haη 8 (by norm_num),
    late_degree_actual_annealed_wedge_risk ha 8 (by norm_num),
    t4_eventually_cut_gate ha haγ 8 (by norm_num),eventually_ge_atTop (12:ℕ)] with n hW hRisk hBad hn
  intro t ht
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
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
  rw [late_degree_terminal_eq_ranks]
  have hTail := terminal_late_prefix_predictor_tail T H g good (lateDegreeActual n) Q B t ht hLate
  dsimp only at hTail
  have hPrefixBad : prob (prefixLaw T H g) (fun w=>decide (¬traceGood good 0 g w))≤5*(n:ℝ)^(-(8:ℝ)) := by
    rw [←rank_accepted_prefix_probability T H g (completeInitial_nodup n)]
    convert hBad using 2
    funext r
    apply Bool.eq_iff_iff.mpr
    simp [actualRankGate,good,t4ActualGood]
    rfl
  have hPred : prob (prefixLaw T H g)
      (fun w=>decide (traceGood good 0 g w ∧ t/4<terminalVectorEnergy (Q (host g w))))=
      lateDegreeNativePrefixTail a base n (t/4) := by
    unfold lateDegreeNativePrefixTail
    exact (rank_accepted_prefix_probability T H g (completeInitial_nodup n) _).symm
  rw [hPred] at hTail
  have hB := (late_degree_prefix_const_add_scale T good (lateDegreeAllWedgeRisk 8 n) H g C 3
    (by unfold C; positivity)).trans (add_le_add_left (mul_le_mul_of_nonneg_left hRisk (by norm_num)) C)
  exact hTail.trans (add_le_add (add_le_add_right hPrefixBad _) (mul_le_mul_of_nonneg_left hB (by positivity)))

#print axioms native_actual_terminal_degree_energy_from_prefix_tail_bound
end
end JSP960.TerminalDegreeAdaptive
