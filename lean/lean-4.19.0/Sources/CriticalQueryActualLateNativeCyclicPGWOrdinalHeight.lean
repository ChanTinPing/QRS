module

public import CriticalQueryActualLateNativeReferenceForestAtomPGWDecorated
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section

def nativePgwParentRank (s : ℕ) (D : ForestPlantedOrdinalFrame)
    (hU : NativePGWUniqueParents s D) (x : ℕ) : ℕ :=
  if h : s≤x∧x<D.known then (hU x h.1 h.2).choose else 0

theorem native_pgw_parent_rank_edge (s : ℕ) (D : ForestPlantedOrdinalFrame)
    (hU : NativePGWUniqueParents s D) (x : ℕ) (hx : s≤x∧x<D.known) :
    (nativePgwParentRank s D hU x,x)∈D.parentPairs := by
  rw [nativePgwParentRank,dite_eq_left hx]
  exact (hU x hx.1 hx.2).choose_spec.1

def nativePgwOrdinalHeight (s : ℕ) (D : ForestPlantedOrdinalFrame)
    (hD : ForestPlantedOrdinalParentGood s D) (hU : NativePGWUniqueParents s D) (x : ℕ) : ℕ :=
  if hx : s≤x∧x<D.known then
    nativePgwOrdinalHeight s D hD hU (nativePgwParentRank s D hU x)+1
  else 0
termination_by x
decreasing_by exact (hD.2.2 _ (native_pgw_parent_rank_edge s D hU x hx)).1

theorem native_pgw_ordinal_height_zero (s : ℕ) (D : ForestPlantedOrdinalFrame)
    (hD : ForestPlantedOrdinalParentGood s D) (hU : NativePGWUniqueParents s D) (x : ℕ) :
    nativePgwOrdinalHeight s D hD hU x=0↔ ¬(s≤x∧x<D.known) := by
  rw [nativePgwOrdinalHeight]
  by_cases h : s≤x∧x<D.known <;> simp [h]

theorem native_pgw_ordinal_height_parent_step (s : ℕ) (D : ForestPlantedOrdinalFrame)
    (hD : ForestPlantedOrdinalParentGood s D) (hU : NativePGWUniqueParents s D)
    (a b : ℕ) (h : (a,b)∈D.parentPairs) :
    a=nativePgwParentRank s D hU b ∧
      nativePgwOrdinalHeight s D hD hU b=nativePgwOrdinalHeight s D hD hU a+1 := by
  have hh := hD.2.2 _ h
  have hb : s≤b∧b<D.known := hh.2
  have he : a=nativePgwParentRank s D hU b := by
    rw [nativePgwParentRank,dite_eq_left hb]
    exact (hU b hb.1 hb.2).choose_spec.2 a h
  refine ⟨he,?_⟩
  nth_rewrite 1 [nativePgwOrdinalHeight]
  rw [dite_eq_left hb,←he]

theorem native_pgw_ordinal_height_adjacent (ls : List ℕ) (D : ForestPlantedOrdinalFrame)
    (hD : ForestPlantedOrdinalParentGood ls.sum D) (hU : NativePGWUniqueParents ls.sum D)
    (a b : ℕ) (h : (a,b)∈nativePGWDecoratedNatPairs ls D) :
    let c := nativePgwOrdinalHeight ls.sum D hD hU
    c a≤c b+1 ∧ (c b<c a→b=nativePgwParentRank ls.sum D hU a) := by
  dsimp only
  unfold nativePGWDecoratedNatPairs at h
  rcases mem_union.mp h with h|h
  · have ⟨ha,hb⟩ := native_pgw_seed_bounds 0 ls a b h
    have h0 := (native_pgw_ordinal_height_zero ls.sum D hD hU a).2 (by intro h; omega)
    have h1 := (native_pgw_ordinal_height_zero ls.sum D hD hU b).2 (by intro h; omega)
    simp [h0,h1]
  · rcases (native_pgw_symmetrized_mem D.parentPairs a b).mp h with h|h
    · have hh := (native_pgw_ordinal_height_parent_step ls.sum D hD hU a b h).2
      constructor <;> omega
    · obtain ⟨hb,hh⟩ := native_pgw_ordinal_height_parent_step ls.sum D hD hU b a h
      exact ⟨hh.le,fun _=>hb⟩

#print axioms native_pgw_ordinal_height_parent_step
#print axioms native_pgw_ordinal_height_adjacent
end
end JSP960.CriticalQuery.FixedSample

