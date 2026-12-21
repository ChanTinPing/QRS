module

public import CriticalQueryTrueResidualForestActualForestEdgeTotal
public import CriticalQueryTrueResidualForestActualHoleAdaptiveTail
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {V E X : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq X]

omit [DecidableEq E] in
/-- The truly inspected exterior is exactly the retained sample minus
the physical labels in the touched components, not an independently
fed set of holes. -/
theorem forest_physical_edit_hole_is_omission (a b : E→V) (R : Finset X)
    (G : SimpleGraph X) [DecidableRel G.Adj] (S T : Finset E) (f : V→X) (hf : Function.Injective f) :
    let Z := (univ : Finset V).image f
    let J := (forestEditRegion a b S T).image f
    J⊆Z ∧ J.card=(forestEditRegion a b S T).card ∧
    forestPhysicalEditHole a b R G S T f=residualClosedHole G R (Z\J) := by
  classical
  dsimp only
  refine ⟨image_subset_image (subset_univ _),card_image_of_injective _ hf,?_⟩
  unfold forestPhysicalEditHole
  congr 1
  ext x
  constructor
  · intro hx
    obtain ⟨u,_,rfl⟩:=mem_image.mp hx
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _),?_⟩
    rintro h
    obtain ⟨v,hv,he⟩:=mem_image.mp h
    exact u.property (hf he ▸ hv)
  · intro hx
    obtain ⟨v,_,rfl⟩:=mem_image.mp (mem_sdiff.mp hx).1
    have hv : v∉forestEditRegion a b S T := fun h=>(mem_sdiff.mp hx).2 (mem_image_of_mem _ h)
    exact mem_image_of_mem (f ∘ Subtype.val) (mem_univ (⟨v,hv⟩ : ForestEditOutside a b S T))

theorem forest_physical_edit_density_from_all_omissions (a b : E→V)
    (hNe : ∀ i,a i≠b i) (R : Finset X) (G : SimpleGraph X) [DecidableRel G.Adj]
    (S T : Finset E) (f : V→X) (hf : Function.Injective f) (p base tol : ℝ)
    (K : ℕ) (hPos : 0<edgeHeatBathRate p S T)
    (hSize : forestActualEditFootprint a b p S T≤(K:ℝ))
    (hDensity : ∀ J⊆(univ : Finset V).image f,J.card≤K →
      |forestHoleDensity G (residualClosedHole G R ((univ : Finset V).image f\J))-base|≤tol) :
    |forestHoleDensity G (forestPhysicalEditHole a b R G S T f)-base|≤tol := by
  obtain ⟨hJS,hJ,hH⟩:=forest_physical_edit_hole_is_omission a b R G S T f hf
  rw [forest_edit_footprint_region_card a b hNe p S T hPos] at hSize
  rw [hH]
  apply hDensity _ hJS
  rw [hJ]
  exact_mod_cast hSize

end
end JSP960.CriticalQuery.Predictable

