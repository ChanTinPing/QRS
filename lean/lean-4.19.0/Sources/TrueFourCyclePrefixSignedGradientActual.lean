module

public import TrueFourCyclePrefixSignedGradientCentered
public import BookSingleSurvivalAllPairPool
public import TerminalDegreeLateEnergyThinPredictorGuard
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.AllPairPool JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival
open scoped BigOperators Classical
noncomputable section

def prefixAdjacency (G : Graph) {N : ℕ} (u v : Fin N) : ℝ :=
  if u≠v ∧ canonicalEdge u.val v.val ∈ G then 1 else 0

theorem prefixAdjacency_symm (G : Graph) {N : ℕ} (u v : Fin N) :
    prefixAdjacency G u v = prefixAdjacency G v u := by
  unfold prefixAdjacency
  exact if_congr (by simp [canonicalEdge, min_comm, max_comm, ne_comm]) rfl rfl

theorem prefixAdjacency_square (G : Graph) {N : ℕ} {u v : Fin N} (huv : u≠v) :
    signedSquare (prefixAdjacency G) u v =
      ((allPairWedges (physicalCompleteOffers N) G (canonicalEdge u.val v.val)).card:ℝ) := by
  classical
  have hT (t : Offer) : t ∈ physicalCompleteOffers N ↔ faceVerts t ⊆ range N := by
    exact mem_physicalCompleteOffers
  have hUV : u.val≠v.val := fun h=>huv (Fin.ext h)
  change signedSquare (prefixAdjacency G) u v = ((allPairWedges (physicalCompleteOffers N) G (edge u.val v.val)).card:ℝ)
  rw [allPairWedges_card_eq_commonNeighbors (physicalCompleteOffers N) (range N) hT
    (mem_range.mpr u.isLt) (mem_range.mpr v.isLt) hUV G]
  let S := (univ : Finset (Fin N)).filter fun x =>
    u≠x ∧ canonicalEdge u.val x.val ∈ G ∧ v≠x ∧ canonicalEdge v.val x.val ∈ G
  have hSum : signedSquare (prefixAdjacency G) u v = (S.card:ℝ) := by
    unfold signedSquare
    rw [← sum_boole]
    apply sum_congr rfl
    intro x _
    rw [prefixAdjacency_symm G x v]
    unfold prefixAdjacency
    by_cases h1 : u ≠ x ∧ canonicalEdge u.val x.val ∈ G <;>
      by_cases h2 : v ≠ x ∧ canonicalEdge v.val x.val ∈ G <;> simp [h1,h2]
  rw [hSum]
  congr 1
  apply card_bij (fun x _ => x.val)
  · intro x hx
    simp only [S,mem_filter,mem_univ,true_and] at hx
    simp [commonNeighbors, x.isLt, show x.val ≠ u.val from
      fun h=>hx.1 (Fin.ext h.symm), show x.val ≠ v.val from fun h=>hx.2.2.1 (Fin.ext h.symm)]
    exact ⟨hx.2.1,hx.2.2.2⟩
  · intro x _ y _ h
    exact Fin.ext h
  · intro x hx
    simp only [commonNeighbors,mem_filter] at hx
    obtain ⟨hx,hDifferent,hEdges⟩ := hx
    let y : Fin N := ⟨x,mem_range.mp hx⟩
    refine ⟨y,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    have hu : u.val ∈ ({u.val,v.val} : Finset ℕ) := mem_insert_self _ _
    have hv : v.val ∈ ({u.val,v.val} : Finset ℕ) := mem_insert_of_mem (mem_singleton_self _)
    refine ⟨?_,hEdges _ hu,?_,hEdges _ hv⟩
    · intro h
      exact hDifferent ((congrArg Fin.val h) ▸ hu)
    · intro h
      exact hDifferent ((congrArg Fin.val h) ▸ hv)

#print axioms prefixAdjacency_square
end
end JSP960.TrueFourCycle
