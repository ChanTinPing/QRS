module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedRootTape
public import BookPrivateCavitySameMStaticTrueDegreeGateCurvatureWitness
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Topology Classical ENNReal
noncomputable section

set_option maxHeartbeats 650000 in
theorem degree_gate_native_tape_physical_endpoints (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (A : Finset Offer) (u v : ℕ) (g : Graph) (base : Offer) (hG : g.Nodup)
    (hr : canonicalEdge u v∈g) :
    let T := liveProposals A g
    let hw : ∀ q∈T,Eligible g q := fun _ hq=>(Finset.mem_filter.mp hq).2
    let C := physicalCatalog g T hw
    let e : CutEdge g := ⟨canonicalEdge u v,List.mem_toFinset.mpr hr⟩
    ∀ (τ : CutFace T) (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T))),
    Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M) →
      (C.degreeGateNativeTapeJet τ M e 1).v 0=degreeGatePhysicalRootPay μ u v base A g ∧
      (C.degreeGateNativeTapeJet τ M e 1).v 1=degreeGatePhysicalRootPay μ u v base A (removeOffer g τ.1) := by
  intro T hw C e τ M hM
  let S := degreeGateCoverStart u v base
  let J := C.degreeGateNativeTapeJet τ M e 1
  have hLim (a : ℝ) (ha : a∈Set.Icc (0:ℝ) 1) :
      Tendsto (fun n=>degreeGateSyncPay S T (0,1) (fun _=>true) τ.1 n a) atTop (𝓝 (J.v a)) := by
    have hb : ENNReal.ofReal a≤1 := by simpa using ENNReal.ofReal_le_ofReal ha.2
    let : Fact (ENNReal.ofReal a≤1) := ⟨hb⟩
    obtain ⟨L,hL⟩ := degree_gate_depth_map_limit C τ (.ofReal a) (B:=Fintype.card (CutFace T))
      (by positivity) (fun _=>by exact_mod_cast Finset.card_le_univ _)
    have hv := degree_gate_analytic_mass_limit C τ (.ofReal a) L hL e none ⟨1,by norm_num⟩
    rw [show J.v a=(C.degreeGateNativeTapeJet τ M e 1).v a by rfl,degree_gate_native_tape_jet_value]
    have hPay : (fun n=>degreeGateSyncPay S T (0,1) (fun _=>true) τ.1 n a) =
        (fun n=>(C.gatedMass (degreeGateFixedTypeClock τ (.ofReal a)) n e none 1).toReal) := by
      funext n
      calc
        _ = degreeGateSyncPay S T (0,1) (fun _=>true) τ.1 n (ENNReal.ofReal a).toReal := by rw [ENNReal.toReal_ofReal ha.1]
        _ = _ := degree_gate_sync_pay_eq_native_finite u v base g T hw hr n τ (.ofReal a)
    rw [hPay]
    change Tendsto (fun n=>(C.gatedMass (degreeGateFixedTypeClock τ (.ofReal a)) n e none 1).toReal) atTop _
    simp only [Catalog.privateOffers] at hv
    have hFactors (q : CutFace T) : (degreeGateParameterLimitAt M e q 1).v a=extendMap L e q 1 := by
      rw [degree_gate_parameter_limit_value C τ M hM a ha L hL e q 1 (by norm_num)]
    simp_rw [hFactors]
    simpa only [ENNReal.toReal_sub_of_le hb ENNReal.one_ne_top,ENNReal.toReal_one,ENNReal.toReal_ofReal ha.1] using hv
  refine ⟨?_,?_⟩
  · change J.v 0=_
    rw [degreeGatePhysicalRootPay,ite_eq_left hr]
    exact tendsto_nhds_unique (hLim 0 (by norm_num))
      ((degree_gate_cover_limit_spec μ u v base T).congr
        (fun j=>(degree_gate_sync_zero_plain S T (0,1) (fun _=>true) τ.1 j).symm))
  · change J.v 1=_
    have hL := hLim 1 (by norm_num)
    have hm := degree_gate_live_edge_after_remove g hG τ.1 (canonicalEdge u v) hr
    by_cases hHit : canonicalEdge u v∈τ.1.edges
    · rw [degreeGatePhysicalRootPay,ite_eq_right (fun h=>hm.mp h hHit)]
      have hR : Tendsto (fun k=>degreeGateSyncPay S T (0,1) (fun _=>true) τ.1 k 1)
          atTop (𝓝 0) := by
        apply tendsto_const_nhds.congr'
        exact (eventually_ge_atTop 1).mono fun j hj=>
          (degree_gate_sync_one_removed_root u v base T τ.1 τ.2 hHit j hj).symm
      exact tendsto_nhds_unique hL hR
    · rw [degreeGatePhysicalRootPay,ite_eq_left (hm.mpr hHit),←degree_gate_reduced_types_live A g hG]
      exact degree_gate_sync_one_rebuilt_limit μ u v base T τ.1 τ.2 hHit _ _ hL
        (degree_gate_cover_limit_spec μ u v base (degreeGateReducedTypes T τ.1))

end
end JSP960.BookPrivateCavity
