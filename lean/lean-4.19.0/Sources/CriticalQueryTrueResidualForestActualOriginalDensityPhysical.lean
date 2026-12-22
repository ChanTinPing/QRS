module

public import CriticalQueryTrueResidualForestActualOriginalDensityMoment
public import CriticalQueryTrueResidualForestActualHoleSignedTail
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem forest_original_density_second_from_physical_rows
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (k D B K : ℕ) (hk : k<R.card)
    (hDeg : ∀ x∈R,(R.filter (G.Adj x)).card≤D)
    (hB : ∀ x∈R,∀ y∈R,x≠y → (R.filter (fun z=>G.Adj x z∧G.Adj y z)).card≤B)
    (hSmall : 2*(2*D+2)≤R.card-k)
    (hStar : ∀ z x y,G.Adj z x → G.Adj z y → ¬G.Adj x y)
    (p d E β h : ℝ) (hp : 0≤p) (hE : 0≤E) (hd : d=p*(R.card:ℝ))
    (hMass : ∑ x∈R,∑ y∈R,forestAdjMatrix G x y=(R.card:ℝ)*d)
    (hRows : sliceMean R k (fun S=>if ForestGoodHoleRows G R S p E then 0 else 1)≤β) :
    sliceMean R k (fun S=>(forestOriginalSliceDensityError G R S D K p E h)^2)≤
      (2*(forestPhysicalVarianceBudget R.card k D p E β+(forestPhysicalMeanBudget G R k D B p d)^2)
        +2*(1+(K:ℝ)*forestPhysicalSwapBudget D p E)^2)/(p*h^2)^2 := by
  apply forest_original_slice_density_error_second G R k D K hk.le p E h
  · have hv := forest_actual_hole_density_variance G R k D hk.le p E hp hE hDeg hStar
    dsimp only at hv
    refine hv.trans ?_
    unfold forestPhysicalVarianceBudget forestPhysicalSwapBudget
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply add_le_add_right
    exact mul_le_mul_of_nonneg_left hRows (sq_nonneg _)
  · exact forest_actual_hole_signed_mean_bound G R k D B hk hDeg hB hSmall p d hp hd hMass

#print axioms forest_original_density_second_from_physical_rows
end
end JSP960.CriticalQuery.FixedSample
