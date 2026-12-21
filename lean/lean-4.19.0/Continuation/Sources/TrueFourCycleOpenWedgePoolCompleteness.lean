module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeExcessNativeHost
@[expose] public section

/-! The actual accepted-prefix offer pool supplies exactly the
candidate completeness needed on the geometric host. In particular
one never asks for a live triangle through the unused edge. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem seed_disabled_open_wedge_pool_complete {n : ℕ} {c : ℝ}
    (all : Finset Offer) (g : Graph) (hG : NativeTerminalEndpoint n c all g)
    (T : Offer) (fake : Edge) (hT : fake∈faceEdges T) (U : Offer)
    (hU : faceEdges U⊆(fake::g).toFinset) (hAvoid : fake∉faceEdges U) :
    U∈seedDisabledCatalog all g T := by
  have hReal : Eligible g U := by
    rw [eligible_iff_edges]
    intro e he
    have hx := hU (mem_faceEdges.mpr he)
    rw [List.toFinset_cons,Finset.mem_insert] at hx
    rcases hx with rfl|hx
    · exact (hAvoid (mem_faceEdges.mpr he)).elim
    · exact List.mem_toFinset.mp hx
  have hUT : U≠T := fun h=>hAvoid (h.symm ▸ hT)
  exact (mem_trim_iff _ _ _).mpr
    ⟨List.mem_toFinset.mp (hG.full_pool U hReal),by simpa using hUT⟩

theorem seed_disabled_open_wedge_contains_no_fake
    (all : Finset Offer) (g : Graph) (T : Offer) (fake : Edge)
    (hAbsent : fake∉g.toFinset) :
    ∀ U∈seedDisabledCatalog all g T,fake∉faceEdges U := by
  intro U hU he
  exact hAbsent (List.mem_toFinset.mpr
    (eligible_iff_edges.mp (seed_disabled_catalog_eligible all g T U hU) _ (mem_faceEdges.mp he)))

theorem eligible_triangle_from_open_wedge (g : Graph) (T : Offer) (v a c : ℕ)
    (hvA : v≠a) (hvC : v≠c) (haC : a≠c) (hT : faceVerts T={v,a,c})
    (ha : edge v a∈g.toFinset) (hc : edge v c∈g.toFinset) :
    Eligible (edge a c::g) T := by
  have hV : v∈faceVerts T := hT.symm ▸ (by simp)
  have hA : a∈faceVerts T := hT.symm ▸ (by simp)
  have hC : c∈faceVerts T := hT.symm ▸ (by simp)
  have hE := faceEdges_eq_of_three hV hA hC hvA hvC haC
  rw [eligible_iff_edges]
  intro e he
  have hx := mem_faceEdges.mpr he
  rw [hE] at hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact List.mem_cons_of_mem _ (List.mem_toFinset.mp ha)
  · exact List.mem_cons_of_mem _ (List.mem_toFinset.mp hc)
  · exact List.mem_cons_self

end
end JSP960.TrueFourCycle
