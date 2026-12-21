module

public import CriticalQueryActualLateNativeReferenceForestAtomPGWDecorated
public import CriticalQueryActualLateNativeReferenceForestAtomPGWTV
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable SimpleGraph
open scoped Classical
noncomputable section

theorem native_pgw_seed_ordered_no_triangle (o : ℕ) (ls : List ℕ)
    (hls : ∀ l∈ls,4≤l) (a b c : ℕ) (hab : a<b) (hbc : b<c)
    (h1 : (a,b)∈nativeCyclicCanonicalSeedPairs o ls)
    (h2 : (a,c)∈nativeCyclicCanonicalSeedPairs o ls)
    (h3 : (b,c)∈nativeCyclicCanonicalSeedPairs o ls) : False := by
  induction ls generalizing o with
  | nil => simp [nativeCyclicCanonicalSeedPairs] at h1
  | cons l ls ih =>
    have hl : 4≤l := hls l (by simp)
    have hr : ∀ j∈ls,4≤j := fun j hj=>hls j (by simp [hj])
    change (a,b)∈nativePGWRingBlock o l∪nativeCyclicCanonicalSeedPairs (o+l) ls at h1
    change (a,c)∈nativePGWRingBlock o l∪nativeCyclicCanonicalSeedPairs (o+l) ls at h2
    change (b,c)∈nativePGWRingBlock o l∪nativeCyclicCanonicalSeedPairs (o+l) ls at h3
    by_cases h : (a,b)∈nativePGWRingBlock o l
    · have hb := native_pgw_ring_endpoints o l a b h
      have h2' : (a,c)∈nativePGWRingBlock o l := by
        rcases mem_union.mp h2 with h|h
        · exact h
        · have ha := native_pgw_seed_bounds (o+l) ls a c h
          omega
      have h3' : (b,c)∈nativePGWRingBlock o l := by
        rcases mem_union.mp h3 with h|h
        · exact h
        · have ha := native_pgw_seed_bounds (o+l) ls b c h
          omega
      have hh1 := native_pgw_ring_ordered o l a b (by omega) hab h
      have hh2 := native_pgw_ring_ordered o l a c (by omega) (hab.trans hbc) h2'
      have hh3 := native_pgw_ring_ordered o l b c (by omega) hbc h3'
      rcases hh1 with h1|h1 <;> rcases hh2 with h2|h2 <;> rcases hh3 with h3|h3 <;> omega
    · have h1' := (mem_union.mp h1).resolve_left h
      have ha := native_pgw_seed_bounds (o+l) ls a b h1'
      have h2' : (a,c)∈nativeCyclicCanonicalSeedPairs (o+l) ls := by
        rcases mem_union.mp h2 with h|h
        · have hh := native_pgw_ring_endpoints o l a c h
          omega
        · exact h
      have h3' : (b,c)∈nativeCyclicCanonicalSeedPairs (o+l) ls := by
        rcases mem_union.mp h3 with h|h
        · have hh := native_pgw_ring_endpoints o l b c h
          omega
        · exact h
      exact ih (o+l) hr h1' h2' h3'

theorem native_pgw_decorated_ordered_no_triangle (ls : List ℕ) (D : ForestPlantedOrdinalFrame)
    (hls : ∀ l∈ls,4≤l) (hD : ForestPlantedOrdinalParentGood ls.sum D) (hP : NativePGWUniqueParents ls.sum D)
    (a b c : ℕ) (hab : a<b) (hbc : b<c)
    (h1 : (a,b)∈nativePGWDecoratedNatPairs ls D)
    (h2 : (a,c)∈nativePGWDecoratedNatPairs ls D)
    (h3 : (b,c)∈nativePGWDecoratedNatPairs ls D) : False := by
  by_cases hh : c<ls.sum
  · refine native_pgw_seed_ordered_no_triangle 0 ls hls a b c hab hbc ?_ ?_ ?_
    · exact (native_pgw_decorated_seed_tests ls D hD a b (hab.trans (hbc.trans hh)) (hbc.trans hh)).mp h1
    · exact (native_pgw_decorated_seed_tests ls D hD a c ((hab.trans hbc).trans hh) hh).mp h2
    · exact (native_pgw_decorated_seed_tests ls D hD b c (hbc.trans hh) hh).mp h3
  · have hC := le_of_not_gt hh
    obtain ⟨p,_,hUni⟩ := hP c hC (native_pgw_decorated_bounds ls D hD a c h2).2
    have ha := hUni a ((native_pgw_decorated_parent_tests ls D hD a c (hab.trans hbc) hC).mp h2)
    have hb := hUni b ((native_pgw_decorated_parent_tests ls D hD b c hbc hC).mp h3)
    omega

private theorem native_pgw_sorted_triangle_of_adj (E : Finset (ℕ×ℕ))
    ( _hE : nativePairsWellFormed E)
    (hTri : ∀ a b c,a<b→b<c→(a,b)∈E→(a,c)∈E→(b,c)∈E→False) :
    NoTriangle (nativeGraphOfPairs E) := by
  intro a b c ab ac bc
  have hne := ab.ne
  have hne' := ac.ne
  have hne'' := bc.ne
  rcases lt_or_gt_of_ne hne with h1|h1 <;>
  rcases lt_or_gt_of_ne hne' with h2|h2 <;>
  rcases lt_or_gt_of_ne hne'' with h3|h3
  · exact hTri a b c h1 h3 ab.2.1 ac.2.1 bc.2.1
  · exact hTri a c b h2 h3 ac.2.1 ab.2.1 bc.2.2
  · omega
  · exact hTri c a b h2 h1 ac.2.2 bc.2.2 ab.2.1
  · exact hTri b a c h1 h2 ab.2.2 bc.2.1 ac.2.1
  · omega
  · exact hTri b c a h3 h2 bc.2.1 ab.2.2 ac.2.2
  · exact hTri c b a h3 h1 bc.2.2 ac.2.2 ab.2.2

theorem native_pgw_decorated_no_triangle (ls : List ℕ) (D : ForestPlantedOrdinalFrame)
    (hls : ∀ l∈ls,4≤l) (hD : ForestPlantedOrdinalParentGood ls.sum D) (hP : NativePGWUniqueParents ls.sum D) :
    NoTriangle (nativeGraphOfPairs (nativePGWDecoratedNatPairs ls D)) := by
  apply native_pgw_sorted_triangle_of_adj _ (native_pgw_decorated_wellformed ls D (fun l hl=>le_trans (by norm_num) (hls l hl)) hD)
  exact native_pgw_decorated_ordered_no_triangle ls D hls hD hP

#print axioms native_pgw_decorated_no_triangle
end
end JSP960.CriticalQuery.FixedSample
