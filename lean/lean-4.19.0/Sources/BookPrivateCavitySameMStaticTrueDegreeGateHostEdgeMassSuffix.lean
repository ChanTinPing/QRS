module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostEdgeMassHandshake
public import BookPrivateCavitySameMStaticTrueDegreeGateHostEdgeMassPrefix
public import TerminalDegreeLateEnergyWedgeRate
public import TerminalDegreeLateUnivariatePrefixTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.CriticalQuery JSP960.CriticalQuery.Predictable JSP960.CriticalQuery.FixedSample
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation PrefixCompletion GlobalRankLaw Catalog FirstMoment RankPermutation IntegerCut JointRankLaw JSP960.CodegreeMomentAssembly
open scoped Classical Topology BigOperators
noncomputable section

private theorem edge_degree_real_congr {n : ℕ} {G H : SimpleGraph (Fin n)}
    [dg : DecidableRel G.Adj] [dh : DecidableRel H.Adj] (h : G=H) (v : Fin n) :
    @degreeReal _ _ G dg v=@degreeReal _ _ H dh v := by
  subst H
  rw [Subsingleton.elim dg dh]

private theorem edge_mass_rank_score (n : ℕ) (w : ActualRank (physicalCompleteOffers n)) :
    (∑ v : Fin n,lateDegreeActual n (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) w) v)/2 =
    nativeActualTerminalEdges n w := by
  simp_rw [late_degree_actual_eq_literal,←edge_degree_real_congr (degree_energy_terminal_host_eq n w)]
  unfold nativeActualTerminalEdges degreeReal
  have hD (v : Fin n) : (neighbors (terminalSampleHost n w) v).card=(terminalSampleHost n w).degree v := by
    change _ = ((terminalSampleHost n w).neighborFinset v).card
    congr 1
    ext u
    simp [neighbors,hostHits]
  simp_rw [hD]
  have H : (∑ v : Fin n,(((terminalSampleHost n w).degree v):ℕ):ℝ) =
      2*(((terminalSampleHost n w).edgeFinset.card:ℕ):ℝ) := by
    exact_mod_cast (terminalSampleHost n w).sum_degrees_eq_twice_card_edges
  rw [H]
  ring

set_option maxHeartbeats 1500000 in
theorem degree_gate_native_edge_mass_terminal_tail_bound {a : ℝ} (ha : 0<a)
    (haγ : a<canonicalBFLGamma) (base : Offer) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,0<t →
      prob (nativeRankSampleLaw n)
        (fun w=>decide (t<(nativeActualTerminalEdges n w-degreeGateEdgeMassScore n base (physicalCompleteGraph n))^2))≤
      5*(n:ℝ)^(-(8:ℝ))+degreeGatePrefixEdgeMassBad a base n (t/4)+
      ((n:ℝ)/t)*(6*(n:ℝ)^(3/2+sharedCutEta)+3*((n:ℝ)^3*t4CutError a 8 2 3 n)) := by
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
  let I := degreeGateEdgeMassScore n base g
  let Ds (G : Graph) := (∑ v,lateDegreeActual n G v)/2-I
  let Qs (G : Graph) := (∑ v,Q G v)/2-I
  have hLate (G : Graph) (h : good H G) :
      PrefixMixture.mean (suffixLaw T G)
        (fun w=>∑ v,(lateDegreeActual n (suffixTerminal T G w) v-Q G v)^2)≤B G := by
    refine (late_degree_physical_suffix_energy n T G (lateDegreeRootPay n base G)
      (lateDegreeWedgeRisk 8 n G) (late_degree_rootPay_range n base G)
      (hW G h base (late_degree_thin_cut_live ha hn G h))).trans ?_
    exact add_le_add (late_degree_cut_diagonal hn G h)
      (mul_le_mul_of_nonneg_left (late_degree_all_pairs_sum 8 n G) (by norm_num))
  have hCnon : 0≤(n:ℝ)/4 := by positivity
  have hLs (G : Graph) (h : good H G) :
      PrefixMixture.mean (suffixLaw T G)
        (fun w=>(Ds (suffixTerminal T G w)-Qs G)^2)≤(n:ℝ)/4*B G := by
    have h := hLate G h
    apply le_trans _ (mul_le_mul_of_nonneg_left h hCnon)
    unfold PrefixMixture.mean
    rw [mul_sum]
    apply sum_le_sum
    intro w hw
    rw [mul_left_comm ((n:ℝ)/4)]
    apply mul_le_mul_of_nonneg_left _ ((suffixLaw T G).weight_nonneg _ hw)
    dsimp only [Ds,Qs]
    exact degree_gate_edge_mass_suffix_l2 n _ _ _
  have hTail := terminal_late_univariate_prefix_predictor_tail T H g good Ds Qs (fun G=>(n:ℝ)/4*B G) t ht hLs
  dsimp only at hTail
  have hEr (w : ActualRank T) :
      (Ds (actualRankTerminal T g w))^2=(nativeActualTerminalEdges n w-I)^2 := by
    unfold Ds
    rw [edge_mass_rank_score n w]
  have hCount :
      prob (nativeRankSampleLaw n) (fun w=>decide (t<(nativeActualTerminalEdges n w-I)^2)) =
      prob (mixedLaw T H g) (fun w=>decide (t<(Ds (suffixTerminal T (host g w.1) w.2))^2)) := by
    rw [mixed_terminal_probability_eq_one_rank T H g (completeInitial_nodup n)
      (fun G=>decide (t<(Ds G)^2)) (Fintype.equivFin (OfferType T.toList)).symm]
    change prob (nativeRankSampleLaw n) _=prob (nativeRankSampleLaw n)
      (fun w=>decide (t<(Ds (actualRankTerminal T g w))^2))
    simp_rw [hEr]
  have hPrefixBad : prob (prefixLaw T H g) (fun w=>decide (¬traceGood good 0 g w))≤5*(n:ℝ)^(-(8:ℝ)) := by
    rw [←rank_accepted_prefix_probability T H g (completeInitial_nodup n)]
    convert hBad using 2
    funext r
    apply Bool.eq_iff_iff.mpr
    simp [actualRankGate,good,t4ActualGood]
    rfl
  have hPred : prob (prefixLaw T H g)
      (fun w=>decide (traceGood good 0 g w ∧ t/4<(Qs (host g w))^2))=
      degreeGatePrefixEdgeMassBad a base n (t/4) := by
    unfold degreeGatePrefixEdgeMassBad
    rw [←rank_accepted_prefix_probability T H g (completeInitial_nodup n)]
    apply congrArg _
    funext r
    let w := t4ActualPrefixTrace n r
    change decide (traceGood good 0 g w ∧ t/4<(Qs (host g w))^2) =
      decide (traceGood good 0 g w ∧ t/4<(degreeGateEdgeMassCentered n base (host g w) ())^2)
    by_cases hh : traceGood good 0 g w
    · have hs : good H (host g w) := by simpa using t4_traceGood_extract_endpoint good 0 g w hh
      have hGeo := (complete_accepted_geometry hs.1.1.2.1).2.2
      have hL := degree_gate_t4_good_nonempty n hn a ha H (host g w) hs
      unfold Qs degreeGateEdgeMassCentered
      simp [hh,Q,I,g,degree_gate_edge_mass_predictor_handshake n (host g w) base hGeo hL]
    · simp [hh]
  have hB := (late_degree_prefix_const_add_scale T good (lateDegreeAllWedgeRisk 8 n) H g C 3
    (by unfold C; positivity)).trans (add_le_add_left (mul_le_mul_of_nonneg_left hRisk (by norm_num)) C)
  change prob (nativeRankSampleLaw n) (fun w=>decide (t<(nativeActualTerminalEdges n w-I)^2))≤_
  rw [hCount]
  rw [hPred,prefix_const_mul] at hTail
  refine hTail.trans ?_
  have hTerm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hCnon)
    (div_nonneg (by norm_num : (0:ℝ)≤4) ht.le)
  exact add_le_add (add_le_add_right hPrefixBad _) (hTerm.trans_eq (by dsimp [C]; ring))

#print axioms degree_gate_native_edge_mass_terminal_tail_bound

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
