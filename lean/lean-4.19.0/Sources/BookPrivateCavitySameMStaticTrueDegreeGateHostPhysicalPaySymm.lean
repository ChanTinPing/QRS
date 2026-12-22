module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedRootPhysicalEndpoints
public import BookPrivateCavitySameMStaticTrueDegreeGateCanonicalPredictorBridge
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Topology BigOperators Classical ENNReal
noncomputable section

theorem degree_gate_actual_root_pay_swap (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (A : Finset Offer) (g : Graph) (base : Offer) (u v : ℕ)
    (hLive : (liveProposals A g).Nonempty) :
    degreeGatePhysicalRootPay μ u v base A g=degreeGatePhysicalRootPay μ v u base A g := by
  have he : canonicalEdge u v=canonicalEdge v u := by simp [canonicalEdge,min_comm,max_comm]
  by_cases hu : canonicalEdge u v∈g
  · have hv : canonicalEdge v u∈g := he ▸ hu
    let T := liveProposals A g
    let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
    let C := physicalCatalog g T hw
    obtain ⟨t,ht⟩ := hLive
    let τ : CutFace T := ⟨t,ht⟩
    let : Fact ((0:ℝ≥0∞)≤1) := ⟨zero_le_one⟩
    let e : CutEdge g:=⟨canonicalEdge u v,List.mem_toFinset.mpr hu⟩
    let f : CutEdge g:=⟨canonicalEdge v u,List.mem_toFinset.mpr hv⟩
    have hef : e=f := Subtype.ext he
    have hEqual (n : ℕ) :
        degreeGateFiniteRoot (degreeGateCoverStart u v base) T (0,1) (fun _=>true) n=
        degreeGateFiniteRoot (degreeGateCoverStart v u base) T (0,1) (fun _=>true) n := by
      rw [←degree_gate_sync_zero_plain _ _ _ _ τ.1,←degree_gate_sync_zero_plain
        (degreeGateCoverStart v u base) T (0,1) (fun _=>true) τ.1]
      have h1 := degree_gate_sync_pay_eq_native_finite u v base g T hw hu n τ 0
      have h2 := degree_gate_sync_pay_eq_native_finite v u base g T hw hv n τ 0
      simp only [ENNReal.toReal_zero] at h1 h2
      rw [h1,h2]
      change (C.gatedMass (degreeGateFixedTypeClock τ 0) n e none 1).toReal=
        (C.gatedMass (degreeGateFixedTypeClock τ 0) n f none 1).toReal
      rw [hef]
    rw [degreeGatePhysicalRootPay,ite_eq_left hu,degreeGatePhysicalRootPay,ite_eq_left hv]
    exact tendsto_nhds_unique (degree_gate_cover_limit_spec μ u v base T)
      ((degree_gate_cover_limit_spec μ v u base T).congr (fun n=>(hEqual n).symm))
  · have hv : canonicalEdge v u∉g := he ▸ hu
    rw [degreeGatePhysicalRootPay,ite_eq_right hu,degreeGatePhysicalRootPay,ite_eq_right hv]

end
end JSP960.BookPrivateCavity
