module

public import TrueFourCycleHigherOffPaletteFaceDecode
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival Finset
open scoped Classical
noncomputable section

def higherOffPhysicalRim (root : Fin 4 ↪ ℕ) (i : Fin 4) : Edge :=
  edge (root i) (root (i+1))

theorem higher_off_rim_pairs_injective : Function.Injective higherOffRimPair := by
  intro a b h
  fin_cases a <;> fin_cases b <;> revert h <;> decide

theorem higher_off_physical_rim_injective (root : Fin 4 ↪ ℕ) :
    Function.Injective (higherOffPhysicalRim root) := by
  intro i j h
  apply higher_off_rim_pairs_injective
  have hE := congrArg edgeEnds h
  change edgeEnds (edge (root i) (root (i+1))) =
    edgeEnds (edge (root j) (root (j+1))) at hE
  rw [edgeEnds_edge,edgeEnds_edge] at hE
  apply Finset.map_injective root
  simpa [higherOffRimPair] using hE

theorem higher_off_physical_rim_corner (root : Fin 4 ↪ ℕ) (u i : Fin 4)
    (h : higherOffIncident (root u) (higherOffPhysicalRim root i)) :
    u∈higherOffRimPair i := by
  have hh := (higher_off_incident_edge_iff (root u) (root i) (root (i+1))).mp h
  rcases hh with h₁|h₂
  · simp [higherOffRimPair,root.injective h₁]
  · simp [higherOffRimPair,root.injective h₂]

/-- If two projected rim homes have a common physical seed corner,
their two-index sector is not an opposite pair. -/
theorem higher_off_rim_homes_with_same_seed_corner (root : Fin 4 ↪ ℕ) (z : ℕ)
    (hz : z∈(Finset.univ.map root)) (i j : Fin 4)
    (hi : higherOffIncident z (higherOffPhysicalRim root i))
    (hj : higherOffIncident z (higherOffPhysicalRim root j)) :
    ({i,j}:Finset (Fin 4)).card≤2 ∧ ¬isOppositeRimPair ({i,j}:Finset (Fin 4)) := by
  obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hz
  exact higher_off_shared_seed_corner_adjacency u i j
    (higher_off_physical_rim_corner root u i hi) (higher_off_physical_rim_corner root u j hj)

#print axioms higher_off_rim_homes_with_same_seed_corner
end
end JSP960.TrueFourCycle
