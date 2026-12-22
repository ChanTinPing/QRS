module

public import CriticalQueryTrueResidualInducedHost
public import CriticalQueryTrueResidualWholeSampleCut
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The largest-component exceptional event on the actual hidden
remaining sample, conditional on its literal empty-queue history.
All Perron assumptions concern only the actual eligible host hole. -/
theorem trueFIFO_empty_residual_largest_tail
    (G : SimpleGraph V) [DecidableRel G.Adj] (R S : Finset V) (hS : S⊆R)
    {F : LiveState V} {ys : List (Observation V)}
    (h : TrueBFSRun G S (initialState R) ys F) (hEmpty : active F.queue=[])
    (hE : sliceMean R S.card (eagerWeight (fun _=>1) ys)≠0)
    (k n Δ : ℕ) (hk : S.card-F.processed.card=k+1)
    (hU : 2≤F.unseen.card) (hkU : k+1≤F.unseen.card)
    (hOne : 1≤Δ) (hΔ : ∀ x∈F.unseen,(hostHits G x F.unseen).card≤Δ)
    (δ : ℝ) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hLoss : ((n*Δ:ℕ):ℝ)≤δ*((F.unseen.card:ℝ)-1)/4)
    (φ : V→ℝ) (hφ : ∀ x,1/2≤φ x∧φ x≤2)
    (hRow : ∀ x∈F.unseen,
      (((k:ℝ)+1)/F.unseen.card)*(∑ y∈hostHits G x F.unseen,φ y)≤(1-δ)*φ x) :
    sliceMean R S.card (eagerWeight (fun T=>if ∃ v∈T,n≤(rootedSampleComponent G T v).card
      then (1:ℝ) else 0) ys)/sliceMean R S.card (eagerWeight (fun _=>1) ys)≤
      ((k:ℝ)+1)*(1+δ/8)*Real.exp (-(δ^2/256*(n:ℝ))) := by
  classical
  let U := F.unseen
  let H := residualIsolatedHost G U
  have hf := trueFIFO_empty_hole_slice G R S hS h hEmpty hE
    (fun T=>if ∃ v∈T,n≤(rootedSampleComponent G T v).card then (1:ℝ) else 0)
  obtain ⟨hUG,_,_⟩ := trueFIFO_empty_closed_hole G R S hS h hEmpty
  rw [←hUG,hk] at hf
  rw [hf]
  have hEq : sliceMean U (k+1) (fun T=>if ∃ v∈T,n≤(rootedSampleComponent G T v).card then (1:ℝ) else 0)=
      sliceMean U (k+1) (fun T=>if ∃ v∈T,n≤(rootedSampleComponent H T v).card then (1:ℝ) else 0) := by
    unfold sliceMean
    congr 1
    apply sum_congr rfl
    intro T hT
    have hSub := (mem_powersetCard.mp hT).1
    have he : (∃ v∈T,n≤(rootedSampleComponent G T v).card) ↔
        (∃ v∈T,n≤(rootedSampleComponent H T v).card) := by
      exact exists_congr (fun v=>by
        by_cases hv : v∈T
        · simp [hv,show rootedSampleComponent H T v=rootedSampleComponent G T v from
            rootedSampleComponent_isolatedHost G U T v hSub hv]
        · simp [hv])
    by_cases hv : ∃ v∈T,n≤(rootedSampleComponent G T v).card
    · simp [hv,he.mp hv]
    · simp [hv,show ¬∃ v∈T,n≤(rootedSampleComponent H T v).card from fun H=>hv (he.mpr H)]
  change sliceMean U (k+1) _ ≤ _
  rw [hEq]
  apply true_slice_largest_component_tail H U hU k n Δ hkU hOne _ δ hδ hδ1 hLoss φ hφ
  · intro x
    change (((k:ℝ)+1)/U.card)*(∑ y∈neighbors (residualIsolatedHost G U) x,φ y)≤_
    rw [residualIsolatedHost_neighbors]
    by_cases hx : x∈U
    · simpa only [ite_eq_left hx] using hRow x hx
    · simp [hx]
      exact mul_nonneg (sub_nonneg.mpr hδ1) ((by norm_num : (0:ℝ)≤1/2).trans (hφ x).1)
  · intro x
    change (neighbors (residualIsolatedHost G U) x).card≤Δ
    rw [residualIsolatedHost_neighbors]
    by_cases hx : x∈U
    · simpa only [ite_eq_left hx] using hΔ x hx
    · simp [hx]

end
end JSP960.CriticalQuery.FixedSample
