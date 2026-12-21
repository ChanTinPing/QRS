module

public import CriticalQueryTrueResidualForestChordAllLong
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type*}

def forestPairSlots (i j : I→V) (x : I) (side : Bool) : V :=
  if side then j x else i x

theorem forest_pair_roots_pack (C : ForestMarkedChart V X) (T : Finset V) (r : V→ℕ)
    (J : List I) (i j : I→V)
    (hT : ∀ x∈J,∀ s,forestPairSlots i j x s∈T)
    (hSep : ∀ x∈J,∀ s,∀ y∈J,∀ t, (x,s)≠(y,t) →
      forestChartRoot C r (forestPairSlots i j x s)≠forestChartRoot C r (forestPairSlots i j y t)) :
    let a := fun x=>forestChartRoot C r (i x)
    let b := fun x=>forestChartRoot C r (j x)
    (∀ x∈J,a x≠b x) ∧
    (∀ x∈J,i x∈forestChartPiece C T r (a x)) ∧
    (∀ x∈J,j x∈forestChartPiece C T r (b x)) ∧
    (∀ x∈J,∀ y∈J,x≠y →
      Disjoint (forestChartPiece C T r (a x)∪forestChartPiece C T r (b x))
        (forestChartPiece C T r (a y)∪forestChartPiece C T r (b y))) := by
  classical
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    exact hSep x hx false x hx true (by simp)
  · intro x hx
    exact mem_filter.mpr ⟨hT x hx false,rfl⟩
  · intro x hx
    exact mem_filter.mpr ⟨hT x hx true,rfl⟩
  · intro x hx y hy hn
    apply disjoint_left.mpr
    intro v hv hw
    have hi : ∃ s,forestChartRoot C r v=forestChartRoot C r (forestPairSlots i j x s) := by
      rcases mem_union.mp hv with hv|hv
      · exact ⟨false,(mem_filter.mp hv).2⟩
      · exact ⟨true,(mem_filter.mp hv).2⟩
    have hj : ∃ s,forestChartRoot C r v=forestChartRoot C r (forestPairSlots i j y s) := by
      rcases mem_union.mp hw with hw|hw
      · exact ⟨false,(mem_filter.mp hw).2⟩
      · exact ⟨true,(mem_filter.mp hw).2⟩
    obtain ⟨s,hs⟩ := hi
    obtain ⟨t,ht⟩ := hj
    exact hSep x hx s y hy t (fun h=>hn (congrArg Prod.fst h)) (hs.symm.trans ht)
end
end JSP960.CriticalQuery.FixedSample
