module

public import CriticalQueryTrueResidualForestActualHoleMean
public import CriticalQueryTrueResidualForestActualHoleGood
public import CriticalQueryTrueResidualForestActualHoleDensityOmit
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def forestPhysicalDensityDrop (G : SimpleGraph V) [DecidableRel G.Adj]
    (R S : Finset V) (p : ℝ) : ℝ :=
  forestAdjacencyDiscrepancy (residualClosedHole G R S) (forestAdjMatrix G) p

def forestPhysicalMeanBudget (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (k D B : ℕ) (p d : ℝ) : ℝ :=
  let N := (R.card:ℝ)
  let ρ := (k:ℝ)/N
  let b := ((2*D+2:ℕ):ℝ)
  let ε := (k:ℝ)*(2*(b/(N-k))^2+b*k/(N*(N-k)))+ρ*((B:ℝ)+2)
  p*N+ε*(2*N*d) + (2*ρ+((D:ℝ)+d)*ρ^2)*
    (∑ x∈R,((∑ y∈R,forestAdjMatrix G x y)-d)^2)

def forestPhysicalSwapBudget (D : ℕ) (p E : ℝ) : ℝ :=
  let c := (D:ℝ)+1
  2*c*E+2*c+p*c^2

def forestPhysicalVarianceBudget (N k D : ℕ) (p E β : ℝ) : ℝ :=
  let W := fun e=>2*forestPhysicalSwapBudget D p e
  (k:ℝ)*((W E)^2/2+(W ((D:ℝ)+p*(N:ℝ)))^2*β)

theorem forest_actual_hole_signed_tail (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (k D B : ℕ) (hk : k<R.card)
    (hDeg : ∀ x∈R,(R.filter (G.Adj x)).card≤D)
    (hB : ∀ x∈R,∀ y∈R,x≠y → (R.filter (fun z=>G.Adj x z∧G.Adj y z)).card≤B)
    (hSmall : 2*(2*D+2)≤R.card-k)
    (hStar : ∀ z x y,G.Adj z x → G.Adj z y → ¬G.Adj x y)
    (p d E β t : ℝ) (hp : 0≤p) (hE : 0≤E) (hd : d=p*(R.card:ℝ)) (ht : 0<t)
    (hMass : ∑ x∈R,∑ y∈R,forestAdjMatrix G x y=(R.card:ℝ)*d)
    (hRows : sliceMean R k (fun S=>if ForestGoodHoleRows G R S p E then 0 else 1)≤β) :
    sliceMean R k (fun S=>if t≤|forestPhysicalDensityDrop G R S p| then 1 else 0)≤
      (forestPhysicalVarianceBudget R.card k D p E β+(forestPhysicalMeanBudget G R k D B p d)^2)/t^2 := by
  refine forest_slice_second_moment_tail R k hk.le _ _ _ t ?_ ?_ ht
  · have h := forest_actual_hole_density_variance G R k D hk.le p E hp hE hDeg hStar
    dsimp only at h
    refine h.trans ?_
    unfold forestPhysicalVarianceBudget forestPhysicalSwapBudget
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply add_le_add_right
    exact mul_le_mul_of_nonneg_left hRows (sq_nonneg _)
  · exact forest_actual_hole_signed_mean_bound G R k D B hk hDeg hB hSmall p d hp hd hMass

end
end JSP960.CriticalQuery.FixedSample

