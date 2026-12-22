module

public import BookPrivateCavitySameMStaticTrueDegreeGatePhysicalGenerator
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology Interval
noncomputable section

/-- The witness in the physical one-step generator is the uniform
limit of the **actual second variation**, not an unspecified kernel
having the same integral. -/
theorem degree_gate_physical_root_curvature_witness (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (u v : ℕ) (s0 : Offer) (A : Finset Offer) (G : Graph) (hG : G.Nodup)
    (he : canonicalEdge u v∈G) :
    let s := degreeGateCoverStart u v s0
    let T := liveProposals A G
    ∃ K : Offer→ℝ→ℝ,
      (∀ t∈T,TendstoUniformlyOn (degreeGateSyncCurv s T (0,1) (fun _=>true) t)
        (K t) atTop (Set.Icc 0 1)) ∧
      (∑ t∈T, (degreeGatePhysicalRootPay μ u v s0 A (removeOffer G t)-
                degreeGatePhysicalRootPay μ u v s0 A G)) =
      ∑ t∈T,∫ a in (0:ℝ)..1,(1-a)*K t a := by
  intro s T
  have hT (U : Finset Offer) : degreeGateTyped s U := by
    intro t ht
    have h0 : t∈(∅ : Finset Offer) := ht
    simp at h0
  have hSize : s.roster.card≤s.graph.length := by
    change (∅ : Finset Offer).card ≤ ([(0,1)] : Graph).length
    simp
  have hRoot : (0,1)∈s.graph := (degree_gate_tree_start u v s0).root_mem
  obtain ⟨P,_,K,hP,_,hSum⟩ := degree_gate_infinite_sync_generator μ s T (hT T) hSize (0,1) hRoot
  refine ⟨K,fun t _=>(hP t).2.2.1,?_⟩
  rw [←hSum]
  apply sum_congr rfl
  intro t ht
  have hBefore : P t 0=degreeGatePhysicalRootPay μ u v s0 A G := by
    rw [degreeGatePhysicalRootPay,ite_eq_left he]
    have hL := (hP t).1.tendsto_at (show (0:ℝ)∈Set.Icc 0 1 by norm_num)
    have hR := (degree_gate_cover_limit_spec μ u v s0 T).congr
      (fun j=>(degree_gate_sync_zero_plain s T (0,1) (fun _=>true) t j).symm)
    exact tendsto_nhds_unique hL hR
  rw [hBefore]
  congr 1
  have hL := (hP t).1.tendsto_at (show (1:ℝ)∈Set.Icc 0 1 by norm_num)
  have hm := degree_gate_live_edge_after_remove G hG t (canonicalEdge u v) he
  by_cases hHit : canonicalEdge u v∈t.edges
  · rw [degreeGatePhysicalRootPay,ite_eq_right (fun h=>hm.mp h hHit)]
    have hR : Tendsto (fun k=>degreeGateSyncPay s T (0,1) (fun _=>true) t k 1)
        atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      exact (eventually_ge_atTop 1).mono fun j hj=>
        (degree_gate_sync_one_removed_root u v s0 T t ht hHit j hj).symm
    exact (tendsto_nhds_unique hL hR).symm
  · rw [degreeGatePhysicalRootPay,ite_eq_left (hm.mpr hHit),←degree_gate_reduced_types_live A G hG]
    exact (degree_gate_sync_one_rebuilt_limit μ u v s0 T t ht hHit _ _ hL
      (degree_gate_cover_limit_spec μ u v s0 (degreeGateReducedTypes T t))).symm
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
