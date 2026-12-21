module

public import CriticalQueryTrueResidualForestActualCanonicalRemainder
public import CriticalQueryTrueResidualRootGraph
public import CriticalQueryTrueResidualForestActualCubicRoot
public import CriticalQueryTrueResidualForestActualSampledUniformDegreePower
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample FIFO
open scoped Classical
noncomputable section
variable {V X : Type*} [LinearOrder V] [Fintype V] [DecidableEq X]

omit [DecidableEq X] in
theorem rooted_sample_component_mono (G : SimpleGraph X) (S T : Finset X)
    (h : S⊆T) (v : X) (hv : v∈S) :
    rootedSampleComponent G S v⊆rootedSampleComponent G T v := by
  intro x hx
  have hClosed : sampleNeighborClosed G S (rootedSampleComponent G T v) :=
    fun u hu y hy hAdj=>rootedSampleComponent_closed G T v u hu y (h hy) hAdj
  exact (mem_filter.mp hx).2 _ (rootedSampleComponent_root G T v (h hv)) hClosed

theorem forest_canonical_cubic_monotone_source
    (G : SimpleGraph X) (H S : Finset X)
    (f : ForestPhysicalRetained H G (fun A : SimpleGraph V=>A.IsAcyclic))
    (hf : (univ : Finset V).image f.val⊆S) :
    let F := forestCanonicalRetainedDecode H G f
    forestActualCubicMass forestCanonicalLeft forestCanonicalRight F.val≤
      ∑ x∈S,((rootedSampleComponent G S x).card:ℝ)^2 := by
  dsimp only
  have hGraph : forestGraphicGraph forestCanonicalLeft forestCanonicalRight
      (forestCanonicalRetainedDecode H G f).val=G.comap f.val :=
    forest_canonical_graph_edgeSet _
  rw [forest_actual_cubic_mass_sample_root_sq forestCanonicalLeft forestCanonicalRight _
    G f.val f.property.2.1 hGraph]
  refine (sum_le_sum (s:=((univ : Finset V).image f.val)) ?_).trans
    (sum_le_sum_of_subset_of_nonneg hf (fun _ _ _=>sq_nonneg _))
  intro x hx
  have hh : (rootedSampleComponent G ((univ : Finset V).image f.val) x).card≤
      (rootedSampleComponent G S x).card :=
    card_le_card (rooted_sample_component_mono G _ S hf x hx)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hh) 2

theorem forest_canonical_component_cap_source
    (G : SimpleGraph X) (H S : Finset X)
    (f : ForestPhysicalRetained H G (fun A : SimpleGraph V=>A.IsAcyclic))
    (hf : (univ : Finset V).image f.val⊆S) (m : ℕ)
    (hS : ∀ x∈S,(rootedSampleComponent G S x).card≤m) :
    let F := forestCanonicalRetainedDecode H G f
    ∀ v,(forestComponentVertices ((forestGraphicGraph forestCanonicalLeft forestCanonicalRight F.val).connectedComponentMk v)).card≤m := by
  dsimp only
  intro v
  rw [show forestGraphicGraph forestCanonicalLeft forestCanonicalRight
      (forestCanonicalRetainedDecode H G f).val=G.comap f.val from forest_canonical_graph_edgeSet _,
      forest_label_root_size G f.val f.property.2.1]
  have hv : f.val v∈(univ : Finset V).image f.val := mem_image_of_mem _ (mem_univ _)
  exact (card_le_card (rooted_sample_component_mono G _ _ hf _ hv)).trans (hS _ (hf hv))

theorem forest_canonical_degree_cap_source (G : SimpleGraph X) [DecidableRel G.Adj] (H S : Finset X)
    (f : ForestPhysicalRetained H G (fun A : SimpleGraph V=>A.IsAcyclic))
    (hf : (univ : Finset V).image f.val⊆S) (d : ℕ)
    (hS : ∀ x∈S,(hostHits G x S).card≤d) :
    let F := forestCanonicalRetainedDecode H G f
    ∀ x,(forestGraphicGraph forestCanonicalLeft forestCanonicalRight F.val).degree x≤d := by
  dsimp only
  intro x
  rw [show forestGraphicGraph forestCanonicalLeft forestCanonicalRight
      (forestCanonicalRetainedDecode H G f).val=G.comap f.val from forest_canonical_graph_edgeSet _,
      ←card_neighborFinset_eq_degree]
  have hsub : (((G.comap f.val).neighborFinset x).image f.val)⊆hostHits G (f.val x) S := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    have hv' : f.val v∈(univ : Finset V).image f.val := mem_image_of_mem _ (mem_univ _)
    have he := (mem_neighborFinset _ _ _).mp hv
    exact mem_filter.mpr ⟨hf hv',he⟩
  have h := card_le_card hsub
  rw [card_image_of_injective _ f.property.2.1] at h
  convert h.trans (hS _ (hf (mem_image_of_mem _ (mem_univ _)))) using 1
  congr 1
  ext y
  simp only [mem_neighborFinset]

#print axioms forest_canonical_cubic_monotone_source
#print axioms forest_canonical_degree_cap_source
end
end JSP960.CriticalQuery.Predictable
