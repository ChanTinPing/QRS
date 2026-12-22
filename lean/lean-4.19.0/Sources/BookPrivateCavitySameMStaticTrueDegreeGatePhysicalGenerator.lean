module

public import BookPrivateCavitySameMStaticTrueDegreeGatePhysicalCatalog
public import BookPrivateCavitySameMStaticTrueDegreeGateReducedGenerator
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology Interval
noncomputable section

def degreeGateCoverLimit (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (u v : ℕ) (s0 : Offer) (A : Finset Offer) : ℝ :=
  (degree_gate_root_limit_exists μ (degreeGateCoverStart u v s0) A
    (by intro t ht; have h : t∈(∅ : Finset Offer) := ht; simp at h)
    (0,1) (degree_gate_tree_start u v s0).root_mem (fun _=>true)).choose

theorem degree_gate_cover_limit_spec (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (u v : ℕ) (s0 : Offer) (A : Finset Offer) :
    Tendsto (degreeGateFiniteRoot (degreeGateCoverStart u v s0) A (0,1) (fun _=>true))
      atTop (𝓝 (degreeGateCoverLimit μ u v s0 A)) := by
  unfold degreeGateCoverLimit
  exact ((degree_gate_root_limit_exists μ (degreeGateCoverStart u v s0) A
    (by intro t ht; have h : t∈(∅ : Finset Offer) := ht; simp at h)
    (0,1) (degree_gate_tree_start u v s0).root_mem (fun _=>true)).choose_spec).1

def degreeGatePhysicalRootPay (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (u v : ℕ) (s0 : Offer) (A : Finset Offer) (G : Graph) : ℝ :=
  if canonicalEdge u v∈G then degreeGateCoverLimit μ u v s0 (liveProposals A G) else 0

theorem degree_gate_physical_root_generator (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (u v : ℕ) (s0 : Offer) (A : Finset Offer) (G : Graph) (hG : G.Nodup) :
    ∃ K : Offer→ℝ→ℝ,
      (∑ t∈liveProposals A G,
        (degreeGatePhysicalRootPay μ u v s0 A (removeOffer G t)-degreeGatePhysicalRootPay μ u v s0 A G)) =
      ∑ t∈liveProposals A G,∫ a in (0:ℝ)..1,(1-a)*K t a := by
  by_cases he : canonicalEdge u v∈G
  · let T := liveProposals A G
    obtain ⟨Q,Qafter,K,hQ,hAfter,hSum⟩ := degree_gate_native_cover_generator μ u v s0 T
    have hBase : degreeGatePhysicalRootPay μ u v s0 A G=Q := by
      rw [degreeGatePhysicalRootPay,ite_eq_left he]
      exact tendsto_nhds_unique (degree_gate_cover_limit_spec μ u v s0 T) hQ
    refine ⟨K,?_⟩
    rw [←hSum,hBase]
    apply sum_congr rfl
    intro t ht
    congr 1
    have hPhys := degree_gate_live_edge_after_remove G hG t (canonicalEdge u v) he
    by_cases ht' : canonicalEdge u v∈t.edges
    · rw [degreeGatePhysicalRootPay,ite_eq_right (fun h=>hPhys.mp h ht')]
      have hh := hAfter t ht
      simp only [ite_eq_left ht'] at hh
      exact hh.symm
    · rw [degreeGatePhysicalRootPay,ite_eq_left (hPhys.mpr ht'),←degree_gate_reduced_types_live A G hG]
      have hQafter := hAfter t ht
      simp only [ite_eq_right ht'] at hQafter
      exact tendsto_nhds_unique (degree_gate_cover_limit_spec μ u v s0 _) hQafter
  · refine ⟨fun _ _=>0,?_⟩
    simp only [degreeGatePhysicalRootPay,ite_eq_right he,mul_zero,intervalIntegral.integral_zero,sum_const_zero]
    exact sum_eq_zero (fun t _=>by rw [ite_eq_right (fun h=>he (mem_of_mem_remove h)),sub_zero])
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
