module

public import CriticalQueryTrueResidualWeightedSlice
public import CriticalQueryTrueBatchKernel
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The finite tower law for the exact batch at a genuine host-neighbor
scan. The child-subset H and the remaining-size slice must use the
same original sample, rather than an independent replacement. -/
theorem true_slice_batch_tower (U B : Finset V) (k : ℕ)
    (hk : k≤U.card) (hBU : B⊆U) (F : Finset V→Finset V→ℝ) :
    sliceMean U k (fun S=>F (S∩B) (S\B))=
      pathMean (trueReadSubset U k hk B) (fun H=>sliceMean (U\B) (k-H.card) (F H)) := by
  classical
  rw [trueReadSubset,pathMean_mapLaw,pathMean_sliceLaw]
  let X := U.powersetCard k
  let f := fun S : Finset V=>S∩B
  let Y := X.image f
  have hMap (S) (hS : S∈X) : f S∈Y:=mem_image.mpr ⟨S,hS,rfl⟩
  unfold sliceMean
  change (∑ S∈X,F (f S) (S\B))/(X.card:ℝ)=
    (∑ S∈X,sliceMean (U\B) (k-(f S).card) (F (f S)))/(X.card:ℝ)
  congr 1
  rw [←sum_fiberwise_of_maps_to hMap,←sum_fiberwise_of_maps_to hMap]
  apply sum_congr rfl
  intro H hH
  obtain ⟨S,hS,hh⟩ := mem_image.mp hH
  have hh' : S∩B=H := hh
  have hHB : H⊆B := hh' ▸ inter_subset_right
  have hkH : H.card≤k := by
    rw [←hh',(mem_powersetCard.mp hS).2.symm]
    exact card_le_card inter_subset_left
  have hXF : X.filter (fun S=>f S=H)=fiber U B H k := rfl
  rw [hXF]
  have hL : (∑ T∈fiber U B H k,F (f T) (T\B))=
      ∑ T∈fiber U B H k,F H (T\B) := by
    exact sum_congr rfl (fun T ht=>by rw [show f T=H from (mem_fiber.mp ht).2.2])
  have hR : (∑ T∈fiber U B H k,sliceMean (U\B) (k-(f T).card) (F (f T)))=
      ∑ T∈fiber U B H k,sliceMean (U\B) (k-H.card) (F H) := by
    exact sum_congr rfl (fun T ht=>by rw [show f T=H from (mem_fiber.mp ht).2.2])
  rw [hL,hR,sum_fiber_removed U B H k hBU hHB hkH,sum_const,nsmul_eq_mul,
    card_fiber U B H k hBU hHB hkH,←card_powersetCard]
  let Z := (U\B).powersetCard (k-H.card)
  have hNZ : Z.Nonempty := ⟨S\B,fiber_remove (mem_fiber.mpr ⟨
    (mem_powersetCard.mp hS).1,(mem_powersetCard.mp hS).2,hh'⟩)⟩
  have hPos : (0:ℝ)<Z.card := by exact_mod_cast card_pos.mpr hNZ
  unfold sliceMean
  change (∑ T∈Z,F H T)=(Z.card:ℝ)*((∑ T∈Z,F H T)/(Z.card:ℝ))
  field_simp [hPos.ne']

end
end JSP960.CriticalQuery.FixedSample
