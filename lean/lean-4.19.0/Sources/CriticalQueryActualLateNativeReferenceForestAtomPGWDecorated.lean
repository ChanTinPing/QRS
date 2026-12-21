module

public import CriticalQueryActualLateNativeReferenceForestAtomPGWParent
public import CriticalQueryActualLateNativeReferenceForestAtomPGWRingCount
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
open scoped Classical
noncomputable section

def nativePGWDecoratedNatPairs (ls : List ℕ) (D : ForestPlantedOrdinalFrame) :=
  nativeCyclicCanonicalSeedPairs 0 ls∪symmetrizeOrderedPairs D.parentPairs

theorem native_pgw_symmetrized_mem {I : Type*} [DecidableEq I] (S : Finset (I×I)) (a b : I) :
    (a,b)∈symmetrizeOrderedPairs S ↔ (a,b)∈S∨(b,a)∈S := by
  rw [symmetrizeOrderedPairs,mem_union]
  constructor
  · rintro (h|h)
    · exact Or.inl h
    · obtain ⟨⟨x,y⟩,hi,he⟩ := mem_image.mp h
      have hh : x=b ∧ y=a := ⟨congrArg Prod.snd he,congrArg Prod.fst he⟩
      rcases hh with ⟨rfl,rfl⟩
      exact Or.inr hi
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr (mem_image.mpr ⟨(b,a),h,rfl⟩)

theorem native_pgw_decorated_bounds (ls : List ℕ) (D : ForestPlantedOrdinalFrame)
    (hD : ForestPlantedOrdinalParentGood ls.sum D) (a b : ℕ)
    (h : (a,b)∈nativePGWDecoratedNatPairs ls D) : a<D.known ∧ b<D.known := by
  unfold nativePGWDecoratedNatPairs at h
  rcases mem_union.mp h with h|h
  · have hS := native_pgw_seed_bounds 0 ls a b h
    have hD := hD.1
    omega
  · rcases (native_pgw_symmetrized_mem D.parentPairs a b).mp h with h|h
    · have hb := hD.2.2 _ h
      omega
    · have hb := hD.2.2 _ h
      omega

theorem native_pgw_decorated_wellformed (ls : List ℕ) (D : ForestPlantedOrdinalFrame)
    (hls : ∀ l∈ls,3≤l) (hD : ForestPlantedOrdinalParentGood ls.sum D) :
    nativePairsWellFormed (nativePGWDecoratedNatPairs ls D) := by
  have hSeeds := (native_pgw_seed_pairs_clean 0 ls hls).1
  intro a b h
  unfold nativePGWDecoratedNatPairs at *
  rcases mem_union.mp h with h|h
  · exact ⟨(hSeeds a b h).1,mem_union_left _ (hSeeds a b h).2⟩
  · have hs := (native_pgw_symmetrized_mem D.parentPairs a b).mp h
    have hn : a≠b := by
      rcases hs with h|h
      · exact (hD.2.2 _ h).1.ne
      · exact (hD.2.2 _ h).1.ne'
    exact ⟨hn,mem_union_right _ ((native_pgw_symmetrized_mem D.parentPairs b a).mpr (Or.symm hs))⟩

theorem native_pgw_decorated_raw_card (ls : List ℕ) (D : ForestPlantedOrdinalFrame)
    (hls : ∀ l∈ls,3≤l) (hD : ForestPlantedOrdinalParentGood ls.sum D) :
    (nativePGWDecoratedNatPairs ls D).card=2*D.known := by
  have hP (e : ℕ×ℕ) (h : e∈D.parentPairs) := hD.2.2 e h
  have hDis : Disjoint D.parentPairs (D.parentPairs.image Prod.swap) := by
    apply disjoint_left.mpr
    intro e he h'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h'
    have h1 := (hP _ hu).1
    have h2 := (hP _ he).1
    exact (lt_asymm h1 h2).elim
  have hSeedDis : Disjoint (nativeCyclicCanonicalSeedPairs 0 ls) (symmetrizeOrderedPairs D.parentPairs) := by
    apply disjoint_left.mpr
    rintro ⟨a,b⟩ he h
    have hS := native_pgw_seed_bounds 0 ls a b he
    rcases (native_pgw_symmetrized_mem D.parentPairs a b).mp h with h|h
    · have hb := (hP _ h).2.1
      omega
    · have ha := (hP _ h).2.1
      omega
  unfold nativePGWDecoratedNatPairs
  rw [card_union_of_disjoint hSeedDis,(native_pgw_seed_pairs_clean 0 ls hls).2]
  unfold symmetrizeOrderedPairs
  rw [card_union_of_disjoint hDis,card_image_of_injective _ Prod.swap_injective,hD.2.1]
  have hS := hD.1
  omega

theorem native_pgw_decorated_seed_tests (ls : List ℕ) (D : ForestPlantedOrdinalFrame)
    (hD : ForestPlantedOrdinalParentGood ls.sum D) (a b : ℕ) (ha : a<ls.sum) (hb : b<ls.sum) :
    (a,b)∈nativePGWDecoratedNatPairs ls D ↔ (a,b)∈nativeCyclicCanonicalSeedPairs 0 ls := by
  unfold nativePGWDecoratedNatPairs
  rw [mem_union,native_pgw_symmetrized_mem]
  constructor
  · rintro (h|(h|h))
    · exact h
    · exact (not_le_of_gt hb (hD.2.2 _ h).2.1).elim
    · exact (not_le_of_gt ha (hD.2.2 _ h).2.1).elim
  · exact Or.inl

theorem native_pgw_decorated_parent_tests (ls : List ℕ) (D : ForestPlantedOrdinalFrame)
    (hD : ForestPlantedOrdinalParentGood ls.sum D) (a b : ℕ) (ha : a<b) (hb : ls.sum≤b) :
    (a,b)∈nativePGWDecoratedNatPairs ls D ↔ (a,b)∈D.parentPairs := by
  unfold nativePGWDecoratedNatPairs
  rw [mem_union,native_pgw_symmetrized_mem]
  constructor
  · rintro (h|(h|h))
    · have hS := native_pgw_seed_bounds 0 ls a b h
      omega
    · exact h
    · exact (lt_asymm ha (hD.2.2 _ h).1).elim
  · exact fun h=>Or.inr (Or.inl h)

#print axioms native_pgw_decorated_raw_card
end
end JSP960.CriticalQuery.FixedSample
