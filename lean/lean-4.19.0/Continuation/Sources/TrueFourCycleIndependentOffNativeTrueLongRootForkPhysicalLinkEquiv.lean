module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkHostTapeRead
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem off_long_root_neighbor_endpoint (x y : ℕ) (h : x≠y) :
    offEndpoint x (edge x y)=y := by
  rcases lt_or_gt_of_ne h with hxy|hyx
  · simp [edge_of_le hxy.le,offEndpoint]
  · rw [edge_comm,edge_of_le hyx.le]
    simp [offEndpoint,hyx.ne]

/-- The finite endpoint alphabet and the strict spectral spoke carrier
are exactly equivalent on the very same accepted graph. -/
def offLongRootPhysicalNbrEquiv (N : ℕ) (G : Graph) (x : GraphVertex G)
    (hG : G.Sublist (physicalCompleteGraph N)) :
    effectivePhysicalSpoke G x ≃ OffLongRootNbr N G x.val where
  toFun e := by
    have h := physicalCompleteGraph_labels N (hG.subset (List.mem_toFinset.mp e.1.2))
    have hName := star_edge_offEndpoint x.val e.1.val h.1 e.2
    have hBounds : offEndpoint x.val e.1.val<N := by
      unfold offEndpoint
      split
      · exact h.2
      · exact h.1.trans h.2
    exact ⟨⟨offEndpoint x.val e.1.val,hBounds⟩,by rw [hName.1]; exact e.1.2⟩
  invFun y := ⟨⟨edge x.val y.val.val,y.property⟩, by
    by_cases h : x.val≤y.val.val
    · left; simp [edge_of_le h]
    · right
      change (edge x.val y.val.val).2=x.val
      rw [edge_comm,edge_of_le (le_of_not_ge h)]⟩
  left_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    exact (star_edge_offEndpoint x.val e.1.val
      (physicalCompleteGraph_labels N (hG.subset (List.mem_toFinset.mp e.1.2))).1 e.2).1
  right_inv y := by
    apply Subtype.ext
    apply Fin.ext
    apply off_long_root_neighbor_endpoint
    intro hxy
    have hh := (physicalCompleteGraph_labels N (hG.subset (List.mem_toFinset.mp y.property))).1
    simp [hxy,edge] at hh

theorem off_long_root_physical_link_indicator (N : ℕ) (G : Graph) (x : GraphVertex G)
    (hG : G.Sublist (physicalCompleteGraph N)) (h : ℝ)
    (u v : effectivePhysicalSpoke G x) :
    effectivePhysicalLink G x h u v =
      if edge (offLongRootPhysicalNbrEquiv N G x hG u).val.val
              (offLongRootPhysicalNbrEquiv N G x hG v).val.val∈G.toFinset
      then h⁻¹ else 0 := by
  change (if offEndpoint x.val u.1.val≠offEndpoint x.val v.1.val ∧
    edge (offEndpoint x.val u.1.val) (offEndpoint x.val v.1.val)∈G.toFinset then h⁻¹ else 0)=_
  change _=(if edge (offEndpoint x.val u.1.val) (offEndpoint x.val v.1.val)∈G.toFinset then h⁻¹ else 0)
  by_cases he : edge (offEndpoint x.val u.1.val) (offEndpoint x.val v.1.val)∈G.toFinset
  · have hn : offEndpoint x.val u.1.val≠offEndpoint x.val v.1.val := by
      intro hEq
      have hOrd := (physicalCompleteGraph_labels N (hG.subset (List.mem_toFinset.mp he))).1
      simp [hEq,edge] at hOrd
    simp [he,hn]
  · simp [he]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
