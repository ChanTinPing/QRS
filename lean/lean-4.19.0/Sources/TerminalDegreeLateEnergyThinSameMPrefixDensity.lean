module

public import TerminalDegreeLateEnergyThinSameMCenterLipschitz
public import TerminalEdgeMassNativeSuffixOriginalCount
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CriticalQuery.FixedSample
open JSP960.BookSingleSurvival.GlobalRankLaw JSP960.BookSingleSurvival.PrefixMixture
open scoped BigOperators Topology Classical
noncomputable section

def nativeC4PrefixPredictedDensity (n : ℕ) (r : ActualRank (physicalCompleteOffers n)) : ℝ :=
  2*nativeTerminalEdgeMassMean n (physicalCompleteOffers n)
    (host (physicalCompleteGraph n) (nativeC4OriginalPrefix n r))/((n:ℝ)*((n:ℝ)-1))

theorem native_C4_density_exact_edge_mass (n : ℕ) (r : ActualRank (physicalCompleteOffers n)) :
    observedDensity (nativeC4ObservedRoot n r) =
    2*nativeTerminalEdgeMassScore n (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r)/
      ((n:ℝ)*((n:ℝ)-1)) := by
  let G := terminalSampleHost n r
  let g := actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r
  let A := nativeC4ObservedRoot n r
  have hB (x y : Fin n) : A x y=true↔G.Adj x y := by
    change decide (Sym2.mk x y ∈ c4PhaseHost n g)=true ↔ G.Adj x y
    refine (Iff.of_eq (@decide_eq_true_eq (Sym2.mk x y ∈ c4PhaseHost n g) _)).trans ?_
    unfold c4PhaseHost
    rw [Finset.mem_filter]
    have hMem : Sym2.mk x y ∈ @Finset.univ _ (c4Sym2Fintype n) := @Finset.mem_univ _ (c4Sym2Fintype n) _
    rw [and_iff_right hMem]
    simp only [c4PhaseSite,Sym2.lift_mk]
    refine (Iff.of_eq (@decide_eq_true_eq (adjacent g x.val y.val) _)).trans ?_
    change adjacent g x.val y.val ↔ x.val≠y.val ∧ adjacent g x.val y.val
    refine ⟨fun hx=>⟨?_,hx⟩,And.right⟩
    intro hxy
    rcases hx with h|h
    · exact (physicalRankTerminal_labels n r h).1.ne hxy
    · exact (physicalRankTerminal_labels n r h).1.ne hxy.symm
  have hD (v : Fin n) : observedDegree A v=(G.degree v:ℝ) := by
    rw [native_boolean_graph_degree (Equiv.refl _) G A hB]
    change ((neighbors G v).card:ℝ)=((G.neighborFinset v).card:ℝ)
    norm_cast
    congr 1
    ext u
    simp [neighbors,hostHits]
  have hSum : (∑ v : Fin n,(G.degree v:ℝ))=2*(G.edgeFinset.card:ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  change observedDensity A=_
  unfold observedDensity
  simp only [Fintype.card_fin, hD,hSum]
  rw [native_terminal_edge_score_eq_original_count]
  rfl

theorem native_C4_density_prediction_tail (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n=>prob (t4RankN n) (fun r=>decide
      (ε/(n:ℝ)≤|observedDensity (nativeC4ObservedRoot n r)-nativeC4PrefixPredictedDensity n r|)))
      atTop (𝓝 0) := by
  have hTail := canonical_native_edge_mass_late_noise_tendsto (ε/4) (by positivity)
  apply squeeze_zero' (Eventually.of_forall (fun n=>by
    apply sum_nonneg; intro r hr
    exact mul_nonneg ((t4RankN n).weight_nonneg r hr) (by unfold bit; split <;> norm_num))) _ hTail
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  unfold prob
  apply sum_le_sum
  intro r hr
  apply mul_le_mul_of_nonneg_left _ ((t4RankN n).weight_nonneg r hr)
  by_cases h : ε/(n:ℝ)≤|observedDensity (nativeC4ObservedRoot n r)-nativeC4PrefixPredictedDensity n r|
  · have hx : (2:ℝ)≤n := by exact_mod_cast hn
    have h0 : 0<(n:ℝ) := by linarith
    have h1 : 0<(n:ℝ)-1 := by linarith
    rw [native_C4_density_exact_edge_mass, nativeC4PrefixPredictedDensity, ←sub_div,←mul_sub,abs_div,
      abs_of_pos (mul_pos h0 h1),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    have he : ε/(n:ℝ)*((n:ℝ)*((n:ℝ)-1))=ε*((n:ℝ)-1) := by field_simp
    have H := (le_div_iff₀ (mul_pos h0 h1)).mp h
    rw [he] at H
    have hδ : ε/4*(n:ℝ)≤|nativeOriginalEdgeMassLateNoise n r| := by
      unfold nativeOriginalEdgeMassLateNoise
      have H' := mul_le_mul_of_nonneg_left (show (n:ℝ)/2≤(n:ℝ)-1 by linarith) hε.le
      linarith only [H,H']
    have Hgood : ε/(n:ℝ)≤|observedDensity (nativeC4ObservedRoot n r)-nativeC4PrefixPredictedDensity n r| := by
      rw [native_C4_density_exact_edge_mass,nativeC4PrefixPredictedDensity,←sub_div,←mul_sub,abs_div,
        abs_of_pos (mul_pos h0 h1),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact h
    simp [bit,Hgood,hδ]
  · simp [bit,h]; split <;> norm_num

#print axioms native_C4_density_prediction_tail
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
