module

public import BookPrivateCavitySameMStaticTrueDegreeGateReducedLimit
public import BookPrivateCavitySameMStaticTrueDegreeGateInfiniteGenerator
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set Filter MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology Interval
noncomputable section

theorem degree_gate_rank_mass_absent (A : Finset Offer) (G : Finset Edge)
    (e : Edge) (hNot : e∉G) (mask : Offer→Bool) :
    degreeGateRankMass A G e mask=0 := by
  let I := {t : Offer // t∈A}
  have hProbe (ρ : Fin (Fintype.card I)≃I) :
      degreeGateRankProbe Subtype.val G e mask ρ=false := by
    unfold degreeGateRankProbe
    exact decide_eq_false (fun h=>hNot (degree_gate_setscan_subset _ _ _ h))
  unfold degreeGateRankMass JSP960.CodegreeMomentAssembly.prob
  exact sum_eq_zero (fun ρ _=>by simp [hProbe ρ,JSP960.CodegreeMomentAssembly.bit])

set_option maxHeartbeats 500000 in
theorem degree_gate_sync_one_removed_root (u v : ℕ) (s0 : Offer) (T : Finset Offer)
    (τ : Offer) (hτ : τ∈T) (hRoot : canonicalEdge u v∈τ.edges) (k : ℕ) (hk : 1≤k) :
    degreeGateSyncPay (degreeGateCoverStart u v s0) T (0,1) (fun _=>true) τ k 1=0 := by
  let s := degreeGateCoverStart u v s0
  let c := degreeGateLayers T s k
  have he : (0,1)∈s.graph := (degree_gate_tree_start u v s0).root_mem
  let c₁ := degreeGateLayer T s
  have hExt : DegreeGateExtends c₁ c := degree_gate_layers_extends s T hk
  have hE1 : (0,1)∈c₁.graph := (degree_gate_layer_extends T s).sub _ he
  have hC : (0,1)∈c.graph := hExt.sub _ hE1
  have hFull : degreeGateFullAt c τ (0,1) :=
    hExt.full _ hE1 τ (degree_gate_layer_full T s _ he τ hτ)
  let G := (degreeGateFiltered c.graph (degreeGateSameType c τ)).toFinset
  have hNot : (0,1)∉G := by
    intro h
    exact ((degree_gate_pruned_edge_iff c τ _ hC hFull).mp (List.mem_toFinset.mp h))
      ((degree_gate_truncated_root_physical u v s0 T k).symm ▸ hRoot)
  let pay (S : Finset Offer) :=
    degreeGateRankMass c.roster (degreeGateFiltered c.graph S).toFinset (0,1) (fun _=>true)
  change degreeGateMean pay (degreeGateSameType c τ).toList ∅ 1=0
  have hEq : (∅ : Finset Offer) ∪ (degreeGateSameType c τ).toList.toFinset =
      degreeGateSameType c τ :=
    (Finset.empty_union _).trans (Finset.toList_toFinset _)
  exact (degree_gate_mean_one pay (degreeGateSameType c τ).toList ∅).trans
    ((congrArg pay hEq).trans (degree_gate_rank_mass_absent c.roster G (0,1) hNot (fun _=>true)))

theorem degree_gate_sync_zero_plain (s : DegreeGateCoverChart) (T : Finset Offer)
    (e : Edge) (m : Offer→Bool) (t : Offer) (j : ℕ) :
    degreeGateSyncPay s T e m t j 0=degreeGateFiniteRoot s T e m j := by
  simp [degreeGateSyncPay,degree_gate_mean_zero,degreeGateFiniteRootPruned,
    degreeGateFiniteRoot,degreeGateFiltered]

theorem degree_gate_native_cover_generator (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (u v : ℕ) (s0 : Offer) (T : Finset Offer) :
    let s := degreeGateCoverStart u v s0
    ∃ (Q : ℝ) (Qafter : Offer→ℝ) (K : Offer→ℝ→ℝ),
      Tendsto (degreeGateFiniteRoot s T (0,1) (fun _=>true)) atTop (𝓝 Q) ∧
      (∀ t∈T,if canonicalEdge u v∈t.edges then Qafter t=0 else
        Tendsto (degreeGateFiniteRoot s (degreeGateReducedTypes T t) (0,1) (fun _=>true))
          atTop (𝓝 (Qafter t))) ∧
      (∑ t∈T,(Qafter t-Q)) = ∑ t∈T,∫ a in (0:ℝ)..1,(1-a)*K t a := by
  intro s
  have hTyped (U : Finset Offer) : degreeGateTyped s U := by
    intro t ht
    have h0 : t∈(∅:Finset Offer) := ht
    simp at h0
  have hSize : s.roster.card≤s.graph.length := by
    change (∅ : Finset Offer).card ≤ ([(0,1)] : Graph).length
    simp
  have hRoot : (0,1)∈s.graph := (degree_gate_tree_start u v s0).root_mem
  obtain ⟨Q,hQ,_⟩ := degree_gate_root_limit_exists μ s T (hTyped T) (0,1) hRoot (fun _=>true)
  obtain ⟨P,_,K,hP,_,hSum⟩ := degree_gate_infinite_sync_generator μ s T (hTyped T) hSize (0,1) hRoot
  refine ⟨Q,(fun τ=>P τ 1),K,hQ,?_,?_⟩
  · intro τ hτ
    by_cases hHit : canonicalEdge u v∈τ.edges
    · simp only [ite_eq_left hHit]
      have hL := (hP τ).1.tendsto_at (show (1:ℝ)∈Set.Icc 0 1 by norm_num)
      have hR : Tendsto (fun k=>degreeGateSyncPay s T (0,1) (fun _=>true) τ k 1)
          atTop (𝓝 0) := by
        apply tendsto_const_nhds.congr'
        exact (eventually_ge_atTop 1).mono fun k hk=>(degree_gate_sync_one_removed_root u v s0 T τ hτ hHit k hk).symm
      exact tendsto_nhds_unique hL hR
    · simp only [ite_eq_right hHit]
      obtain ⟨R,hR,_⟩ := degree_gate_root_limit_exists μ s (degreeGateReducedTypes T τ)
        (hTyped _) (0,1) hRoot (fun _=>true)
      have hEq := degree_gate_sync_one_rebuilt_limit μ u v s0 T τ hτ hHit (P τ 1) R
        ((hP τ).1.tendsto_at (show (1:ℝ)∈Set.Icc 0 1 by norm_num)) hR
      rwa [hEq]
  · have hP0 (τ : Offer) : P τ 0=Q := by
      have hL := (hP τ).1.tendsto_at (show (0:ℝ)∈Set.Icc 0 1 by norm_num)
      have hR := hQ.congr (fun k=>(degree_gate_sync_zero_plain s T (0,1) (fun _=>true) τ k).symm)
      exact tendsto_nhds_unique hL hR
    simpa only [hP0] using hSum
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
