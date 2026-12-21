module

public import BookPrivateCavitySameMStaticTrueDegreeGateNativeLimitLaw
public import BookPrivateCavitySameMStaticTrueDegreeGateActualOffPath
public import BookPrivateCavitySameMStaticTrueDegreeGateOffPathProbability
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter intervalIntegral
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped ENNReal BigOperators Topology Classical
noncomputable section

theorem degree_gate_native_branch_children (g : Graph) (T : Finset Offer)
    (hT : ∀ q∈T,Eligible g q) (e : CutEdge g) (q : CutFace T)
    (hq : q∈(physicalCatalog g T hT).offers e) :
    let C := physicalCatalog g T hT
    let D := degreeGateEdgeCatalog T
    ((C.left e q).1=D.left e.1 q.1 ∧ (C.right e q).1=D.right e.1 q.1) ∨
      ((C.left e q).1=D.right e.1 q.1 ∧ (C.right e q).1=D.left e.1 q.1) := by
  intro C D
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

theorem degree_gate_native_branch_hit_transport (g : Graph) (T : Finset Offer)
    (hT : ∀ q∈T,Eligible g q) (τ : CutFace T) (a : ℝ≥0∞) [Fact (a≤1)]
    (n : ℕ) (r : CutEdge g) (q : CutFace T) (s : ℝ)
    (hq : q∈(physicalCatalog g T hT).offers r) :
    (physicalCatalog g T hT).gatedRegularHit (degreeGateFixedTypeClock τ a) n r q s =
      (degreeGateEdgeCatalog T).gatedRegularHit (degreeGateFixedTypeClock τ.1 a) n r.1 q.1 s := by
  unfold Catalog.gatedRegularHit
  apply lintegral_congr
  intro x
  rw [degree_gate_native_catalog_transport g T hT τ a n,
    degree_gate_native_catalog_transport g T hT τ a n]
  rcases degree_gate_native_branch_children g T hT r q hq with h|h
  · rw [h.1,h.2]; rfl
  · rw [h.1,h.2,mul_comm]; rfl

theorem degree_gate_native_branch_fail_transport (g : Graph) (T : Finset Offer)
    (hT : ∀ q∈T,Eligible g q) (τ : CutFace T) (a : ℝ≥0∞) [Fact (a≤1)]
    (n : ℕ) (r : CutEdge g) (q : CutFace T) (s : ℝ)
    (hq : q∈(physicalCatalog g T hT).offers r) :
    let C := physicalCatalog g T hT
    let D := degreeGateEdgeCatalog T
    1-C.gatedBranchLaw (degreeGateFixedTypeClock τ a) n r q (C.gatedHit n r q s) =
      1-D.gatedBranchLaw (degreeGateFixedTypeClock τ.1 a) n r.1 q.1 (D.gatedHit n r.1 q.1 s) := by
  intro C D
  rw [degree_gate_gated_branch_regular_factor C τ a,degree_gate_gated_branch_regular_factor D τ.1 a]
  change (1-(if q=τ then a else 0))*(1-C.gatedRegularHit (degreeGateFixedTypeClock τ a) n r q s) =
    (1-(if q.1=τ.1 then a else 0))*(1-D.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) n r.1 q.1 s)
  rw [degree_gate_native_branch_hit_transport g T hT τ a n r q s hq]
  congr 2
  exact if_congr (⟨fun h=>congrArg Subtype.val h,Subtype.ext⟩) rfl rfl

end
end JSP960.BookPrivateCavity
