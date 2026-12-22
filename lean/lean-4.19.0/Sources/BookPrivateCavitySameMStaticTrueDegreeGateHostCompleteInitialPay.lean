module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostCompleteCatalogue
public import BookPrivateCavitySameMStaticTrueDegreeGateHostRegularInitialTape
public import BookPrivateCavitySameMStaticTrueDegreeGateCurvatureWitness
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Topology BigOperators Classical ENNReal
noncomputable section

set_option maxHeartbeats 650000 in
theorem degree_gate_actual_complete_predictor_constant (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (N : ℕ) (hN : 3≤N) (base : Offer) :
    let g := physicalCompleteGraph N
    let A := physicalCompleteOffers N
    ∀ e∈g,∀ f∈g,degreeGatePhysicalRootPay μ e.1 e.2 base A g=
      degreeGatePhysicalRootPay μ f.1 f.2 base A g := by
  intro g A e he f hf
  let T := liveProposals A g
  let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
  let C := physicalCatalog g T hw
  let τ₀ : Offer := ⟨0,1,2,by decide,by decide⟩
  have hA : τ₀∈A := by
    apply mem_physicalCompleteOffers.mpr
    intro j hj
    simp only [τ₀,faceVerts,Finset.mem_insert,Finset.mem_singleton] at hj
    rw [Finset.mem_range]
    rcases hj with rfl|rfl|rfl <;> omega
  have hτ : τ₀∈T := by
    refine mem_filter.mpr ⟨hA,eligible_iff_edges.mpr ?_⟩
    intro k hk
    simp only [τ₀,Offer.edges,List.mem_cons,List.mem_nil_iff,or_false] at hk
    rcases hk with rfl|rfl|rfl
    all_goals exact Finset.mem_toList.mpr (mem_physicalCompleteEdges.mpr ⟨by decide,by omega⟩)
  let τ : CutFace T:=⟨τ₀,hτ⟩
  have hCe : canonicalEdge e.1 e.2=e := by
    have H := physicalCompleteGraph_labels N he
    exact Prod.ext (min_eq_left H.1.le) (max_eq_right H.1.le)
  have hCf : canonicalEdge f.1 f.2=f := by
    have H := physicalCompleteGraph_labels N hf
    exact Prod.ext (min_eq_left H.1.le) (max_eq_right H.1.le)
  have hE : canonicalEdge e.1 e.2∈g := hCe.symm ▸ he
  have hF : canonicalEdge f.1 f.2∈g := hCf.symm ▸ hf
  let e₀ : CutEdge g := ⟨canonicalEdge e.1 e.2,List.mem_toFinset.mpr hE⟩
  let f₀ : CutEdge g := ⟨canonicalEdge f.1 f.2,List.mem_toFinset.mpr hF⟩
  have hRow : ∀ e : CutEdge g,(C.offers e).card=N-2 := degree_gate_complete_host_catalogue_regular N
  have hEq (n : ℕ) :
      degreeGateFiniteRoot (degreeGateCoverStart e.1 e.2 base) T (0,1) (fun _=>true) n=
      degreeGateFiniteRoot (degreeGateCoverStart f.1 f.2 base) T (0,1) (fun _=>true) n := by
    rw [←degree_gate_sync_zero_plain _ _ _ _ τ.1,←degree_gate_sync_zero_plain
      (degreeGateCoverStart f.1 f.2 base) T (0,1) (fun _=>true) τ.1]
    let : Fact ((0:ℝ≥0∞)≤1) := ⟨zero_le_one⟩
    have h1 := degree_gate_sync_pay_eq_native_finite e.1 e.2 base g T hw hE n τ 0
    have h2 := degree_gate_sync_pay_eq_native_finite f.1 f.2 base g T hw hF n τ 0
    simp only [ENNReal.toReal_zero] at h1 h2
    rw [h1,h2]
    apply congrArg ENNReal.toReal
    exact degree_gate_uniform_zero_regular_catalogue C τ (N-2) hRow
      (degree_gate_physical_catalog_incident g T hw) n e₀ f₀ none none 1
      (by simp only [Catalog.privateOffers,hRow])
  rw [degreeGatePhysicalRootPay,ite_eq_left hE,degreeGatePhysicalRootPay,ite_eq_left hF]
  exact tendsto_nhds_unique (degree_gate_cover_limit_spec μ e.1 e.2 base T)
    ((degree_gate_cover_limit_spec μ f.1 f.2 base T).congr (fun n=>(hEq n).symm))

end
end JSP960.BookPrivateCavity
