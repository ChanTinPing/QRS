module

public import TerminalEdgeMassNativeSuffixMeanBias
public import TerminalEdgeMassNativeSuffixOriginalCount
public import TerminalDegreeLateEnergyWedgeRate
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.CriticalQuery JSP960.CriticalQuery.Predictable JSP960.CriticalQuery.FixedSample JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation PrefixCompletion GlobalRankLaw IntegerCut JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators Topology
noncomputable section

theorem phase_host_is_degree_graph_edges (n : ℕ) (G : Graph) (hCanon : Canonical G) :
    c4PhaseHost n G=(degreePhysicalGraph n G).edgeFinset := by
  ext e
  induction e using Sym2.ind with
  | mk x y =>
    rw [SimpleGraph.mem_edgeFinset]
    simp only [c4PhaseHost,Finset.mem_filter,Finset.mem_univ,true_and]
    change decide (adjacent G x.val y.val)=true ↔ (degreePhysicalGraph n G).Adj x y
    rw [decide_eq_true_eq]
    change ((x.val,y.val)∈G ∨ (y.val,x.val)∈G) ↔ x≠y ∧
      BookJointSurvival.edge x.val y.val∈G.toFinset
    constructor
    · rintro (h|h)
      · have he : x.val<y.val := hCanon _ h
        exact ⟨fun hh=>he.ne (congrArg Fin.val hh),by
          simpa only [BookJointSurvival.edge,min_eq_left he.le,max_eq_right he.le,List.mem_toFinset] using h⟩
      · have he : y.val<x.val := hCanon _ h
        exact ⟨fun hh=>he.ne (congrArg Fin.val hh).symm,by
          simpa only [BookJointSurvival.edge,min_eq_right he.le,max_eq_left he.le,List.mem_toFinset] using h⟩
    · rintro ⟨_,he⟩
      by_cases hh : x.val≤y.val
      · exact Or.inl (by simpa only [BookJointSurvival.edge,min_eq_left hh,max_eq_right hh,List.mem_toFinset] using he)
      · have hh' := le_of_not_ge hh
        exact Or.inr (by simpa only [BookJointSurvival.edge,min_eq_right hh',max_eq_left hh',List.mem_toFinset] using he)

theorem native_suffix_mean_eq_half_degrees (n : ℕ) (T : Finset Offer) (G : Graph) (hCanon : Canonical G) :
    nativeTerminalEdgeMassMean n T G =
      PrefixMixture.mean (suffixLaw T G) (fun w=>(∑ v,lateDegreeActual n (suffixTerminal T G w) v)/2) := by
  have hM := exact_suffix_edge_mass_functional n T G id
  change nativeTerminalEdgeMassMean n T G =
      PrefixMixture.mean (suffixLaw T G) (fun w=>nativeTerminalEdgeMassScore n (suffixTerminal T G w)) at hM
  rw [hM]
  congr 1
  funext w
  have hK : Canonical (suffixTerminal T G w) := fun e he=>hCanon e (mem_of_mem_scan _ _ he)
  unfold nativeTerminalEdgeMassScore
  rw [phase_host_is_degree_graph_edges n _ hK,degree_gate_edge_mass_actual_handshake]

theorem eventually_true_cut_row_lower :
    ∀ᶠ n : ℕ in atTop,∀ a G,t4ActualGood n a (lowerCommonSteps n) G →
      ∀ v : Fin n, √(n:ℝ)/4≤((lateDegreeHostRow n G v).card:ℝ)-1 := by
  have hEx : 0<canonicalBFLError := by norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM]
  have hS : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-canonicalBFLError)<1/4 :=
    ((tendsto_rpow_neg_atTop hEx).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (Iio_mem_nhds (by norm_num))
  filter_upwards [hS,eventually_ge_atTop (16:ℕ)] with n hS hn
  intro a G hg v
  let N := (n:ℝ)
  have hN : 16≤N := by dsimp [N]; exact_mod_cast hn
  have hn0 : 0<N := by linarith
  have hR : 4≤√N := (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    (by rw [Real.sq_sqrt hn0.le]; norm_num; exact hN)
  have hn12 : 12≤n := by omega
  have hp0 := (integer_cut_polynomial_corridor (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hn12).1
  have hp : √N≤N*t4CutP n := by
    have hRpow : N^((1:ℝ)/2)≤N*N^(sharedCutEta-1/2) := by
      conv_rhs => lhs; rw [←Real.rpow_one N]
      rw [←Real.rpow_add hn0]
      exact Real.rpow_le_rpow_of_exponent_le (show 1≤N by linarith)
        (by norm_num [sharedCutEta])
    rw [Real.sqrt_eq_rpow]
    exact hRpow.trans (mul_le_mul_of_nonneg_left hp0 hn0.le)
  obtain ⟨hND,_,hGeo⟩ := complete_accepted_geometry hg.1.1.2.1
  change √N/4≤((degreeSite (degreePhysicalGraph n G) v).card:ℝ)-1
  rw [degree_physical_row_exact G hND (fun e he=>(hGeo e he).1) (fun e he=>(hGeo e he).2)]
  have hLo := (abs_lt.mp (t4_cut_degree_uniform n a G hg v.val v.isLt)).1
  have hSmall := mul_le_mul_of_nonneg_right hS.le (show 0≤N*t4CutP n from (Real.sqrt_nonneg _).trans hp)
  linarith only [hLo,hSmall,hp,hR]

set_option maxHeartbeats 1200000 in
theorem eventually_native_suffix_edge_mean_bias {a : ℝ} (ha : 0<a) (haThin : a≤2*sharedCutEta) :
    ∀ᶠ n : ℕ in atTop,∀ G, t4ActualGood n a (lowerCommonSteps n) G→∀ base,
      |nativeTerminalEdgeMassMean n (physicalCompleteOffers n) G-degreeGateEdgeMassScore n base G|≤
        (2/√(n:ℝ))*lateDegreeAllWedgeRisk 8 n G := by
  filter_upwards [eventually_true_cut_row_lower,late_degree_actual_wedge_compare ha haThin 8 (by norm_num),
    eventually_ge_atTop (12:ℕ)] with n hRow hCmp hn
  intro G hg base
  have hLive := late_degree_thin_cut_live ha hn G hg
  have hGeo := (complete_accepted_geometry hg.1.1.2.1).2.2
  have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hD : 0<√(n:ℝ)/4 := by positivity
  rw [native_suffix_mean_eq_half_degrees n _ G (fun e he=>(hGeo e he).1),
    ←degree_gate_edge_mass_predictor_handshake n G base hGeo hLive]
  exact (thin_suffix_edge_sum_mean_bias_amortized n G base (√(n:ℝ)/4) 8 hD
    (hRow a G hg) (fun v y z hy hz hne=>(hCmp G hg base hLive v y z hy hz hne).1)).trans_eq (by ring)

#print axioms eventually_native_suffix_edge_mean_bias

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
