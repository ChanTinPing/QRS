module

public import BookJointSurvivalRelativeInducedSlack
public import BookPrivateCavityPhysicalCompleteState
@[expose] public section

/-! Specialize the joint-book upper to the very same complete graph
and roster used by the physical tracking modules. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity
noncomputable section

abbrev completeInitialList := physicalCompleteGraph
abbrev completeTriangleRoster := physicalCompleteOffers

theorem completeInitial_mem (n x y : ℕ) :
    (x,y) ∈ completeInitialList n ↔ x < y ∧ y < n :=
  Finset.mem_toList.trans mem_physicalCompleteEdges

theorem completeInitial_nodup (n : ℕ) : (completeInitialList n).Nodup :=
  (physicalCompleteStateOK_start n).1

theorem completeInitial_mass (n : ℕ) :
    ((completeInitialList n).toFinset.card:ℝ) = lowerCommonM₀ n := by
  change ((physicalCompleteEdges n).toList.toFinset.card:ℝ) = (n.choose 2:ℝ)
  rw [Finset.toList_toFinset,physicalCompleteEdges_card]

theorem completeTriangleRoster_card (n : ℕ) : (completeTriangleRoster n).card ≤ n^3 :=
  physicalCompleteOffers_card_le n

theorem completeTriangleRoster_covers (n : ℕ) (G : Graph)
    (hLab : ∀ e ∈ G.toFinset, e.2 < n) :
    ∀ t, Eligible G t → t ∈ completeTriangleRoster n := by
  intro t ht
  have hc := hLab _ (List.mem_toFinset.mpr ht.2.1)
  apply mem_physicalCompleteOffers.mpr
  intro v hv
  rw [Finset.mem_range]
  simp only [faceVerts,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact t.ab.trans (t.bc.trans hc)
  · exact t.bc.trans hc
  · exact hc

end
end JSP960.BookJointSurvival.Timeline
