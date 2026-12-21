module

public import CriticalQueryTrueResidualForestGraphicPoincare
public import CriticalQueryTrueResidualForestPhysicalSwitchEnergy
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {E V Ω β C : Type*} [Fintype E] [DecidableEq E] [Fintype Ω]
  [Fintype β] [DecidableEq β] [Fintype C]

/-- Specialized physical energy bound for a true acyclic readout versus
the Bernoulli product law conditioned to be acyclic on the fixed host.
There is no assumption about the true law's edge-independence or any
auxiliary reference spectral gap. -/
theorem forest_graphic_physical_eventTV
    (a b : E→V) (hI : Function.Injective (fun i=>s(a i,b i)))
    (hNe : ∀ i,a i≠b i) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (P : FiniteLaw Ω)
    (F : Ω→FeasibleEdgeState E (forestGraphicFeasible a b))
    (X : (FeasibleEdgeState E (forestGraphicFeasible a b))→
      (FeasibleEdgeState E (forestGraphicFeasible a b))→Ω→β)
    (U L H J : ℝ) (hH : 0≤H)
    (good : Ω→FeasibleEdgeState E (forestGraphicFeasible a b)→Prop) [DecidableRel good]
    (density : Ω→ℝ) (foot : Ω→FeasibleEdgeState E (forestGraphicFeasible a b)→ℝ)
    (hit : Ω→FeasibleEdgeState E (forestGraphicFeasible a b)→C→ℝ) (sz : Ω→C→ℝ)
    (hRate : ∀ ω,∑ y : FeasibleEdgeState E (forestGraphicFeasible a b),edgeHeatBathRate p (F ω).val y.val≤U)
    (hHit : ∀ ω y c,0≤hit ω y c)
    (hFootNonneg : ∀ ω y,0≤foot ω y)
    (hNum : ∀ ω y,∑ c,hit ω y c≤H)
    (hFoot : ∀ ω y,foot ω y≤∑ c,hit ω y c*sz ω c)
    (hLoad : ∀ ω c,∑ y,edgeHeatBathRate p (F ω).val y.val*hit ω y c≤J*sz ω c)
    (hGood : ∀ ω y,good ω y →
      forestExteriorClippedLog P F X
        (edgeProductConditionedLaw (forestGraphicFeasible a b) (forest_graphic_empty a b) p hp hp1)
          (F ω) y (X (F ω) y ω)≤(density ω+L*foot ω y)^2) :
    EventTVBound (mapLaw P F).mass
      (edgeProductConditionedLaw (forestGraphicFeasible a b) (forest_graphic_empty a b) p hp hp1).mass
      (√((4/(1-p))*(2*U*mean P (fun ω=>(density ω)^2)+
        2*L^2*H*J*mean P (fun ω=>∑ c,(sz ω c)^3)+
        mean P (fun ω=>∑ y,edgeHeatBathRate p (F ω).val y.val*(if good ω y then 0 else 1))))) := by
  let q := edgeProductConditionedLaw (forestGraphicFeasible a b) (forest_graphic_empty a b) p hp hp1
  let K := fun x y : FeasibleEdgeState E (forestGraphicFeasible a b)=>edgeHeatBathRate p x.val y.val
  have hPoincare (f : FeasibleEdgeState E (forestGraphicFeasible a b)→ℝ) :
      finiteVariance q f≤((2/(1-p))/2)*∑ x,∑ y,q.mass x*K x y*(f x-f y)^2 := by
    exact (forest_graphic_reference_poincare a b hI hNe p hp hp1 f).trans_eq (by ring)
  have h := forest_physical_switch_energy P F X q
    (edge_product_conditioned_positive _ _ p hp hp1) K (2/(1-p)) U L H J
    (div_nonneg (by norm_num) (sub_pos.mpr hp1).le) hH
    (fun x y=>edge_heat_bath_rate_nonneg p hp.le hp1.le x.val y.val)
    (edge_heat_bath_detailed_balance _ _ p hp hp1) hPoincare
    good density foot hit sz hRate hHit hFootNonneg hNum hFoot hLoad hGood
  convert h using 3
  ring

end
end JSP960.CriticalQuery.Predictable

