module

public import CriticalQueryTrueResidualForestLiftShadowGap
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {E V : Type*} [Fintype E] [DecidableEq E]

/-- The edge-product law conditioned on acyclicity. Its heat bath runs at one
unit rate per candidate edge. No external spectral-gap assumption. -/
theorem forest_graphic_reference_poincare
    (a b : E→V) (hI : Function.Injective (fun i=>s(a i,b i)))
    (hNe : ∀ i,a i≠b i) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (f : FeasibleEdgeState E (forestGraphicFeasible a b)→ℝ) :
    let q := edgeProductConditionedLaw (forestGraphicFeasible a b) (forest_graphic_empty a b) p hp hp1
    finiteVariance q f≤(2/(1-p))*
      ((1/2:ℝ)*∑ x,∑ y,q.mass x*edgeHeatBathRate p x.val y.val*(f x-f y)^2) := by
  let F := forestGraphicFeasible a b
  let hF := forest_graphic_empty a b
  let hDC := forest_graphic_down_closed a b
  let m := Fintype.card E+1
  have hm : Fintype.card E≤m := by unfold m; omega
  have hm0 : 0<m := by unfold m; omega
  apply forest_reference_poincare_from_polarized F hDC hF p hp hp1 m hm hm0 _ f
  let q := edgeProductConditionedLaw F hF p hp hp1
  let R := forestPolarizedLift F m hm q
  intro g
  apply forest_lift_gap_from_all_links F hDC m hm0 R
  intro S hS hP
  exact forest_graphic_every_link_negative a b hI hNe m hm p hp hp1 S (by omega) hP

end
end JSP960.CriticalQuery.Predictable

