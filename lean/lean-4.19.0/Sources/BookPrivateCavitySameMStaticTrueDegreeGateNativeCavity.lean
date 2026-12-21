module

public import BookPrivateCavitySameMStaticTrueDegreeGateCatalogTransport
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter intervalIntegral
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped ENNReal BigOperators Topology Classical
noncomputable section

theorem degree_gate_native_catalog_transport (g : Graph) (T : Finset Offer)
    (hT : ∀ q∈T,Eligible g q) (τ : CutFace T) (a : ℝ≥0∞) [Fact (a≤1)]
    (n : ℕ) (r : CutEdge g) (p : Option (CutFace T)) (s : ℝ) :
    (physicalCatalog g T hT).gatedMass (degreeGateFixedTypeClock τ a) n r p s =
      (degreeGateEdgeCatalog T).gatedMass (degreeGateFixedTypeClock τ.1 a) n r.1 (p.map Subtype.val) s := by
  let C := physicalCatalog g T hT
  let D := degreeGateEdgeCatalog T
  have hRos (e : CutEdge g) : (C.offers e).image Subtype.val=D.offers e.1 := by
    ext q
    change q∈(C.offers e).image Subtype.val ↔ q∈T.filter (fun q=>e.1∈q.edges.toFinset)
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨j.2,List.mem_toFinset.mpr (mem_faceEdges.mp
        ((mem_physicalCatalog g T hT j e).mp hj))⟩
    · intro h
      obtain ⟨hq,he⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨⟨q,hq⟩,(mem_physicalCatalog g T hT ⟨q,hq⟩ e).mpr
        (mem_faceEdges.mpr (List.mem_toFinset.mp he)),rfl⟩
  have hPriv (e : CutEdge g) (p : Option (CutFace T)) :
      (C.privateOffers e p).image Subtype.val=D.privateOffers e.1 (p.map Subtype.val) := by
    cases p with
    | none => exact hRos e
    | some q =>
      change ((C.offers e).erase q).image Subtype.val = ((D.offers e.1).erase q.1)
      ext y
      rw [←hRos]
      constructor
      · intro h
        obtain ⟨z,hz,rfl⟩ := mem_image.mp h
        exact mem_erase.mpr ⟨fun h=> (mem_erase.mp hz).1 (Subtype.ext h), mem_image_of_mem _ (mem_of_mem_erase hz)⟩
      · intro h
        obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_of_mem_erase h)
        exact mem_image.mpr ⟨z,mem_erase.mpr ⟨fun e=>(mem_erase.mp h).1 (congrArg Subtype.val e),hz⟩,rfl⟩
  have hPair (e : CutEdge g) (q : CutFace T) (hq : q∈C.offers e) :
      ((C.left e q).1=D.left e.1 q.1 ∧ (C.right e q).1=D.right e.1 q.1) ∨
      ((C.left e q).1=D.right e.1 q.1 ∧ (C.right e q).1=D.left e.1 q.1) := by
    have he := (mem_physicalCatalog g T hT q e).mp hq
    have hC := cutCatalog_children T.attach (physicalFace g T hT) (physicalFace_card g T hT)
      e q ((mem_physicalFace g T hT q e).mpr he)
    dsimp only at hC
    change (physicalFace g T hT q).erase e={C.left e q,C.right e q} ∧ C.left e q≠C.right e q at hC
    have hD := degree_gate_edge_catalog_children T e.1 q.1 (mem_faceEdges.mp he)
    change (q.1.edges.toFinset.erase e.1)={D.left e.1 q.1,D.right e.1 q.1} ∧ _ at hD
    have hQ (z : CutEdge g) (hz : z∈(physicalFace g T hT q).erase e) :
        z.1=D.left e.1 q.1 ∨ z.1=D.right e.1 q.1 := by
      have hZ : z.1∈q.1.edges.toFinset.erase e.1 :=
        mem_erase.mpr ⟨fun h=>(mem_erase.mp hz).1 (Subtype.ext h),
          List.mem_toFinset.mpr (mem_faceEdges.mp ((mem_physicalFace g T hT q z).mp (mem_of_mem_erase hz)))⟩
      rwa [hD.1,Finset.mem_insert,Finset.mem_singleton] at hZ
    have hL := hQ (C.left e q) (by rw [hC.1]; simp)
    have hR := hQ (C.right e q) (by rw [hC.1]; simp)
    rcases hL with l|l <;> rcases hR with r|r
    · exact False.elim (hC.2 (Subtype.ext (l.trans r.symm)))
    · exact Or.inl ⟨l,r⟩
    · exact Or.inr ⟨l,r⟩
    · exact False.elim (hC.2 (Subtype.ext (l.trans r.symm)))
  exact degree_gate_catalog_relabel_mass C D Subtype.val Subtype.val Subtype.val_injective
    hPriv hPair τ a n r p s

theorem degree_gate_sync_pay_eq_native_finite (u v : ℕ) (s0 : Offer) (g : Graph)
    (T : Finset Offer) (hT : ∀ q∈T,Eligible g q) (hr : canonicalEdge u v∈g)
    (n : ℕ) (τ : CutFace T) (a : ℝ≥0∞) [Fact (a≤1)] :
    degreeGateSyncPay (degreeGateCoverStart u v s0) T (0,1) (fun _=>true) τ.1 n a.toReal =
      ((physicalCatalog g T hT).gatedMass (degreeGateFixedTypeClock τ a) n
        ⟨canonicalEdge u v,List.mem_toFinset.mpr hr⟩ none 1).toReal := by
  rw [degree_gate_native_catalog_transport g T hT τ a n]
  exact degree_gate_sync_pay_eq_private_tape u v s0 T n τ.1 a

end
end JSP960.BookPrivateCavity
