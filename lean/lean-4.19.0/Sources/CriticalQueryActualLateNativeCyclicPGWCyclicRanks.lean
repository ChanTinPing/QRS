module

public import CriticalQueryActualLateNativeReferenceForestAtomPGWReach
public import CriticalQueryTrueResidualForestNativeCoreOrientation
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section

/-- Any simple cycle in a clean decorated polygon is contained in its
seed roster. A maximal non-root index on a hypothetical cycle would
have two smaller parents, contrary to literal FIFO uniqueness. -/
theorem native_pgw_cycle_only_seed_ranks
    (ls : List ℕ) (D : ForestPlantedOrdinalFrame)
    (hD : ForestPlantedOrdinalParentGood ls.sum D) (hU : NativePGWUniqueParents ls.sum D)
    (m : ℕ) (hm : 3≤m+2) (e : Fin (m+2)↪ℕ)
    (hE : ∀ i,(e i,e (i+1))∈nativePGWDecoratedNatPairs ls D) :
    ∀ i,e i<ls.sum := by
  intro i
  by_contra! hI
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (univ : Finset (Fin (m+2))) e
      ⟨i,mem_univ i⟩
  have hM : ls.sum≤e j := hI.trans (hj i (mem_univ i))
  have h₁ : (e j,e (j+1))∈nativePGWDecoratedNatPairs ls D := hE j
  have h₂ : (e (j-1),e j)∈nativePGWDecoratedNatPairs ls D := by
    simpa only [sub_add_cancel] using hE (j-1)
  have hW' (a : ℕ) : (a,e j)∈nativePGWDecoratedNatPairs ls D→a≠e j := by
    intro h
    unfold nativePGWDecoratedNatPairs at h
    rcases mem_union.mp h with h|h
    · have hS := (native_pgw_seed_bounds 0 ls a (e j) h).2
      omega
    · rcases (native_pgw_symmetrized_mem D.parentPairs a (e j)).mp h with h|h
      · exact (hD.2.2 _ h).1.ne
      · exact (hD.2.2 _ h).1.ne'
  have hS₁ : (e (j+1),e j)∈nativePGWDecoratedNatPairs ls D := by
    unfold nativePGWDecoratedNatPairs at *
    rcases mem_union.mp h₁ with h₁|h₁
    · have hs := (native_pgw_seed_bounds 0 ls (e j) (e (j+1)) h₁).2.1
      omega
    · exact mem_union_right _ ((native_pgw_symmetrized_mem D.parentPairs _ _).mpr
        (Or.symm ((native_pgw_symmetrized_mem D.parentPairs _ _).mp h₁)))
  have hLess₁ : e (j+1)<e j := lt_of_le_of_ne (hj (j+1) (mem_univ _)) (hW' _ hS₁)
  have hLess₂ : e (j-1)<e j := lt_of_le_of_ne (hj (j-1) (mem_univ _)) (hW' _ h₂)
  have hP₁ := (native_pgw_decorated_parent_tests ls D hD _ _ hLess₁ hM).mp hS₁
  have hP₂ := (native_pgw_decorated_parent_tests ls D hD _ _ hLess₂ hM).mp h₂
  obtain ⟨p,_,hUni⟩ := hU (e j) hM (hD.2.2 _ hP₁).2.2
  have h := (hUni _ hP₁).trans (hUni _ hP₂).symm
  exact (forest_cycle_both_neighbors_distinct (m+2) hm j) (e.injective h)

#print axioms native_pgw_cycle_only_seed_ranks
end
end JSP960.CriticalQuery.FixedSample

