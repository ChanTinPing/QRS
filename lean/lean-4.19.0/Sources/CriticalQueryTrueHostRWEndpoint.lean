module

public import CriticalQueryHostEndpointMixVariance
public import CriticalQueryHostConnectorPerron
public import CriticalQueryTrueResidualForestSpectralProbability
@[expose] public section

/-! The endpoint mixing bound is for the actual ordinary-neighbor
walk of the terminal host, with its actual degree stationary law. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem degreeReal_eq_forest_univ_degree (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    forestHostDegree univ (forestAdjMatrix G) x=degreeReal G x := by
  classical
  unfold forestHostDegree forestAdjMatrix degreeReal neighbors hostHits
  have hh : (((univ : Finset V).filter (fun y=>G.Adj x y)).card:ℝ)=
      ∑ y : V, if G.Adj x y then (1:ℝ) else 0 := by
    rw [card_eq_sum_ones,Nat.cast_sum,sum_filter]
    apply sum_congr rfl
    intro y _
    by_cases h : G.Adj x y <;> simp [h]
  rw [hh]
  apply sum_congr rfl
  intro y _
  by_cases h : G.Adj x y <;> simp [h]

theorem real_uniform_neighbor_transition_matches_host (G : SimpleGraph V) [DecidableRel G.Adj]
    (hN : ∀ x,(neighbors G x).Nonempty) (x y : V) :
    (ordinaryNeighborLaw G hN x).mass y=
      forestHostTransition univ (forestAdjMatrix G) x y := by
  classical
  unfold ordinaryNeighborLaw uniformRootLaw
  simp only [forestHostTransition,degreeReal_eq_forest_univ_degree]
  change (if y∈neighbors G x then 1/(degreeReal G x) else 0)=_
  by_cases he : G.Adj x y
  · have hy : y∈neighbors G x := mem_filter.mpr ⟨mem_univ _,he⟩
    simp only [hy,ite_true,forestAdjMatrix,ite_eq_left he]
  · have hy : y∉neighbors G x := fun hy=>he ((mem_filter.mp hy).2)
    simp only [hy,ite_false,forestAdjMatrix,ite_eq_right he,zero_div]

theorem true_walk_reach_matches_host_eval (G : SimpleGraph V) [DecidableRel G.Adj]
    (hN : ∀ x,(neighbors G x).Nonempty) (y : V) (s : ℕ) (x : V) :
    targetReach (ordinaryNeighborLaw G hN) y s x =
      forestPathEval univ (fun _=>forestHostTransition univ (forestAdjMatrix G)) (forestPoint y) s x := by
  induction s generalizing x with
  | zero =>
    unfold targetReach forestPathEval forestPoint
    by_cases h : x=y <;> simp [h]
  | succ s ih =>
    unfold targetReach forestPathEval pathMean forestKernelApply
    simp only [real_uniform_neighbor_transition_matches_host G hN,ih]

omit [DecidableEq V] in
theorem forestSpectralOpOK_div_scale (G : SimpleGraph V) (δ : ℝ)
    (hD : 0<forestActualMeanDegree (univ : Finset V) G)
    (hδ : 0≤δ) (hs : forestSpectralOpOK (univ : Finset V) G δ)
    (f : V→ℝ) :
    (∑ x, (forestKernelApply univ (fun x y=>forestAdjMatrix G x y/
      forestActualMeanDegree univ G-1/(Fintype.card V:ℝ)) f x)^2)≤
      (Real.sqrt δ/forestActualMeanDegree univ G)^2*(∑ x,(f x)^2) := by
  let D := forestActualMeanDegree (univ : Finset V) G
  have hScale (x : V) :
      forestKernelApply univ (fun x y=>forestAdjMatrix G x y/D-1/(Fintype.card V:ℝ)) f x=
      forestKernelApply univ (fun x y=>forestAdjMatrix G x y-D/(Fintype.card V:ℝ)) f x/D := by
    unfold forestKernelApply
    rw [sum_div]
    apply sum_congr rfl
    intro y _
    have hd : 0 < D := hD
    field_simp [hd.ne']
  rw [div_pow,Real.sq_sqrt hδ]
  change (∑ x,(forestKernelApply univ (fun x y=>forestAdjMatrix G x y/D-1/(Fintype.card V:ℝ)) f x)^2)≤_
  simp only [hScale,div_pow,←sum_div]
  have hh := div_le_div_of_nonneg_right (hs f) (sq_nonneg D)
  unfold forestSq at hh
  simpa only [D,div_mul_eq_mul_div] using! hh

theorem actual_host_rw_endpoint_mix (G : SimpleGraph V) [DecidableRel G.Adj]
    (hN : ∀ x,(neighbors G x).Nonempty) (δ : ℝ) (hδ : 0≤δ)
    (hD : 0<forestActualMeanDegree (univ : Finset V) G)
    (hmin : ∀ x,forestActualMeanDegree (univ : Finset V) G/2≤degreeReal G x)
    (hOp : forestSpectralOpOK (univ : Finset V) G δ)
    (s : ℕ) (x y : V) :
    let A := forestAdjMatrix G
    let D := forestActualMeanDegree univ G
    let v := forestUniformMean (univ : Finset V) (fun x=>(1-degreeReal G x/D)^2)
    let ω := Real.sqrt (12*(Real.sqrt δ/D)^2+18*v)
    |targetReach (ordinaryNeighborLaw G hN) y s x/(forestHostStationary univ A y)-1|≤
      ω^s*(2*(Fintype.card V:ℝ)) := by
  let : Nonempty V := ⟨x⟩
  rw [true_walk_reach_matches_host_eval]
  have hn : (0:ℝ)<((univ : Finset V).card:ℝ) := by
    rw [card_univ]
    exact_mod_cast Fintype.card_pos
  have hOp' (f : V→ℝ) := forestSpectralOpOK_div_scale G δ hD hδ hOp f
  have hmin' : ∀ x∈(univ : Finset V),forestActualMeanDegree (univ : Finset V) G/2≤
      forestHostDegree univ (forestAdjMatrix G) x := by
    intro x _
    rw [degreeReal_eq_forest_univ_degree]
    exact hmin x
  have H := variance_gap_gives_two_sided_endpoint_mix (univ : Finset V) (forestAdjMatrix G)
    (forestActualMeanDegree univ G) (Real.sqrt δ/forestActualMeanDegree univ G)
    hD hn (forest_actual_mean_degree_eq _ G hn) hmin'
    (fun a _ b _=>forest_adj_matrix_symm G a b)
    (by simpa only [card_univ] using hOp')
    s x y (mem_univ _) (mem_univ _)
  simpa only [card_univ,degreeReal_eq_forest_univ_degree] using H

#print axioms actual_host_rw_endpoint_mix
end
end JSP960.CriticalQuery.FixedSample

