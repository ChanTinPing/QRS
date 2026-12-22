module

public import CriticalQueryTrueResidualRootSizeMoment
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

def residualIsolatedHost (G : SimpleGraph V) (U : Finset V) : SimpleGraph V where
  Adj x y := x∈U ∧ y∈U ∧ G.Adj x y
  symm := ⟨fun _ _ h=>⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun x h=>G.loopless.irrefl x h.2.2⟩

instance residualIsolatedHost_decidable (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    DecidableRel (residualIsolatedHost G U).Adj :=
  fun x y => inferInstanceAs (Decidable (x∈U ∧ y∈U ∧ G.Adj x y))

theorem rootedSampleComponent_congr_on_sample
    (G H : SimpleGraph V) (S : Finset V) (v : V) (hv : v∈S)
    (hGH : ∀ x∈S,∀ y∈S,G.Adj x y↔H.Adj x y) :
    rootedSampleComponent G S v=rootedSampleComponent H S v := by
  classical
  have hSub (G H : SimpleGraph V) (hGH : ∀ x∈S,∀ y∈S,G.Adj x y→H.Adj x y) :
      rootedSampleComponent G S v⊆rootedSampleComponent H S v := by
    intro x hx
    obtain ⟨hxS,hxD⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hxS,?_⟩
    intro D hD hC
    have hD' : v∈D∩S := mem_inter.mpr ⟨hD,hv⟩
    have hC' : sampleNeighborClosed G S (D∩S) := by
      intro a ha b hb hab
      exact mem_inter.mpr ⟨hC a (mem_inter.mp ha).1 b hb (hGH a (mem_inter.mp ha).2 b hb hab),hb⟩
    exact (mem_inter.mp (hxD _ hD' hC')).1
  exact Subset.antisymm (hSub G H (fun x hx y hy=>(hGH x hx y hy).mp))
    (hSub H G (fun x hx y hy=>(hGH x hx y hy).mpr))

theorem rootedSampleComponent_isolatedHost
    (G : SimpleGraph V) (U S : Finset V) (v : V) (hS : S⊆U) (hv : v∈S) :
    rootedSampleComponent (residualIsolatedHost G U) S v=rootedSampleComponent G S v := by
  apply rootedSampleComponent_congr_on_sample _ _ S v hv
  intro x hx y hy
  change (x∈U ∧ y∈U ∧ G.Adj x y) ↔ G.Adj x y
  exact ⟨fun h=>h.2.2,fun h=>⟨hS hx,hS hy,h⟩⟩

variable [Fintype V]
theorem residualIsolatedHost_neighbors
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (x : V) :
    neighbors (residualIsolatedHost G U) x=if x∈U then hostHits G x U else ∅ := by
  classical
  ext y
  by_cases hx : x∈U <;> simp [neighbors,hostHits,residualIsolatedHost,hx]

end
end JSP960.CriticalQuery.FixedSample
