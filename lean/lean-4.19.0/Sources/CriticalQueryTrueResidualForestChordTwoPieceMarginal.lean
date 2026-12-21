module

public import CriticalQueryTrueResidualForestChordOneMarkMarginal
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V X : Type*} [DecidableEq V]

/-- The two marked labels in two different cut pieces are exactly
independent, for arbitrary real tests (not merely adjacency). -/
theorem forest_chart_two_piece_marginal (C : ForestMarkedChart V X) (H : Finset X)
    (T : Finset V) (rank : V→ℕ) (hC : C.Valid H T rank)
    (p : Option X) (hp : p.elim True (·∈H)) (μ : V→X→ℝ) (hμ : C.Marginals H T p μ)
    (a b i j : V) (hab : a≠b)
    (hi : i∈forestChartPiece C T rank a) (hj : j∈forestChartPiece C T rank b)
    (Q : X→X→ℝ) (f : V→X) (hf : ∀ k,f k∈H) :
    let P := forestChartPiece C T rank a
    let R := forestChartPiece C T rank b
    forestChartIntegrate H (P.toList++R.toList)
      (fun g=>Q (g i) (g j)*(∏ u∈P,C.factor p g u)*(∏ u∈R,C.factor p g u)) f =
      ∑ x∈H,∑ y∈H,Q x y*μ i x*μ j y := by
  classical
  let P := forestChartPiece C T rank a
  let R := forestChartPiece C T rank b
  let A := fun x : X=>forestChartWeighted C P p (fun g=>if g i=x then (1:ℝ) else 0)
  let B := fun y : X=>forestChartWeighted C R p (fun g=>if g j=y then (1:ℝ) else 0)
  have hP := forest_chart_piece_valid C H T rank hC a
  have hR := forest_chart_piece_valid C H T rank hC b
  have h1 (x : X) (hx : x∈H) : forestChartIntegrate H P.toList (A x) f=μ i x := by
    unfold A
    rw [forest_chart_one_mark_integral C H P rank hP p hp μ
      (forest_chart_piece_inherits_marginals C H T rank a p μ hμ) i hi (fun y=>if y=x then 1 else 0)
      P.toList P.nodup_toList (toList_toFinset _) f hf]
    simp [hx]
  have h2 (y : X) (hy : y∈H) : forestChartIntegrate H R.toList (B y) f=μ j y := by
    unfold B
    rw [forest_chart_one_mark_integral C H R rank hR p hp μ
      (forest_chart_piece_inherits_marginals C H T rank b p μ hμ) j hj (fun x=>if x=y then 1 else 0)
      R.toList R.nodup_toList (toList_toFinset _) f hf]
    simp [hy]
  have hEq (g : V→X) (hg : ∀ k,g k∈H) :
      Q (g i) (g j)*(∏ u∈P,C.factor p g u)*(∏ u∈R,C.factor p g u) =
        ∑ x∈H,∑ y∈H,Q x y*(A x g*B y g) := by
    have he : ∀ x y,Q x y*(A x g*B y g) =
        if g i=x then (if g j=y then Q x y*(∏ u∈P,C.factor p g u)*(∏ u∈R,C.factor p g u)
          else 0) else 0 := by
      intro x y
      by_cases hx : g i=x <;> by_cases hy : g j=y <;>
        simp [A,B,forestChartWeighted,hx,hy,mul_assoc]
    simp_rw [he]
    simp only [Finset.sum_ite_irrel,Finset.sum_ite_eq,hg i,hg j,if_true,sum_const_zero]
  dsimp only
  rw [forest_chart_integrate_congr H (P.toList++R.toList) _ _ hEq f hf,
    forest_chart_integrate_finset_sum]
  apply sum_congr rfl
  intro x hx
  rw [forest_chart_integrate_finset_sum]
  apply sum_congr rfl
  intro y hy
  rw [forest_chart_integrate_const_mul]
  change Q x y*forestChartIntegrate H (P.toList++R.toList) (fun g=>A x g*B y g) f = _
  rw [forest_chart_distinct_piece_tests C H T rank hC a b hab P.toList R.toList
    (fun v hv=>by simpa using hv) (fun v hv=>by simpa using hv) p
    (fun g=>if g i=x then 1 else 0) (fun g=>if g j=y then 1 else 0)
    (fun g g' he=>by dsimp only; rw [he i hi]) (fun g g' he=>by dsimp only; rw [he j hj]) f]
  change Q x y*(forestChartIntegrate H P.toList (A x) f*
    forestChartIntegrate H R.toList (B y) f)=_
  rw [h1 x hx,h2 y hy]
  ring
end
end JSP960.CriticalQuery.FixedSample
