module

public import CriticalQueryTrueResidualForestLiftLaw
public import CriticalQueryTrueResidualForestLiftBayes
public import CriticalQueryTrueResidualForestEdgeHeatEnergy
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

def forestPolarizedDown (F : Finset E→Prop) (hDC : ∀ x y : Finset E,y⊆x → F x→F y)
    (m : ℕ) (hm0 : 0<m) (x : ForestLiftTop F m) : FiniteLaw (forestLiftRoster F m) :=
  forestLiftDown F hDC x.val (by apply Finset.card_pos.mp; rw [card_disjSum,x.property]; exact hm0)

/-- The sole outstanding spectral input is the clique-independent
log-concave down-up Poincaré bound on the *exact* polarized law.
The output is for the original rate-one-per-edge heat bath, not for
the augmented walk or an auxiliary fixed-size forest law. -/
theorem forest_reference_poincare_from_polarized
    (F : Finset E→Prop) (hDC : ∀ x y : Finset E,y⊆x → F x→F y)
    (hF : F ∅) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (m : ℕ) (hm : Fintype.card E≤m) (hm0 : 0<m)
    (hGap :
      let q := edgeProductConditionedLaw F hF p hp hp1
      let R := forestPolarizedLift F m hm q
      let D := forestPolarizedDown F hDC m hm0
      let U := forestLiftUp R D
      ∀ f : ForestLiftTop F m→ℝ,finiteVariance R f≤
        ((m:ℝ)/2)*∑ x,∑ y,∑ x',downUpTripleWeight R D U x y x'*(f x-f x')^2)
    (f : FeasibleEdgeState E F→ℝ) :
    let q := edgeProductConditionedLaw F hF p hp hp1
    finiteVariance q f≤(2/(1-p))*
      ((1/2:ℝ)*∑ x,∑ y,q.mass x*edgeHeatBathRate p x.val y.val*(f x-f y)^2) := by
  classical
  let q := edgeProductConditionedLaw F hF p hp hp1
  let R := forestPolarizedLift F m hm q
  let D := forestPolarizedDown F hDC m hm0
  let U := forestLiftUp R D
  let Z := fun x : FeasibleEdgeState E F=>∑ e∈x.val,(f x-f (forestFeasibleErase F hDC x e))^2
  have hmpos : 0<(m:ℝ) := by exact_mod_cast hm0
  have hμ := forest_polarized_lift_real_marginal F m hm q
  have hE (x : ForestLiftTop F m) :
      (∑ y,(D x).mass y*(f x.val.1-f y.1)^2)≤Z x.val.1/(m:ℝ) := by
    exact (forest_lift_down_real_energy F hDC x.val _ x.property f).le
  have hP := forest_poincare_project_down_up R D U (fun x=>x.val.1) Prod.fst q hμ
    (m:ℝ) hmpos (forest_lift_up_triple_symm R D) hGap f Z hE
  have ht := forest_edge_deletion_energy_eq F hDC hF p hp hp1 f
  change _=(1-p)*∑ x,q.mass x*Z x at ht
  change finiteVariance q f≤_
  rw [ht]
  refine hP.trans_eq ?_
  field_simp [(sub_pos.mpr hp1).ne']
  ring
end
end JSP960.CriticalQuery.Predictable
