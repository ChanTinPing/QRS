module

public import CriticalQueryTrueResidualForestNativeRingOmission
public import CriticalQueryTrueResidualForestActualHoleMean
public import CriticalQueryTrueResidualSimplePaths
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem forest_adj_kernel_pow_three_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    forestKernelIterate univ (forestAdjMatrix G) (forestPointAtom y) 3 x=residualThreeWalks G y x := by
  let A := forestAdjMatrix G
  have h1 (z : V) : forestKernelIterate univ A (forestPointAtom y) 1 z=A z y := by
    change (∑ v,A z v*forestPointAtom y v)=A z y
    simp only [forestPointAtom,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  have h2 (z : V) : forestKernelIterate univ A (forestPointAtom y) 2 z=residualRawTwoWalks G z y := by
    change (∑ v,A z v*forestKernelIterate univ A (forestPointAtom y) 1 v)=_
    simp_rw [h1]
    have h (v : V) : A z v*A v y=if v∈neighbors G y then A z v else 0 := by
      have hm : v∈neighbors G y↔G.Adj v y := by simp [neighbors,hostHits,G.adj_comm]
      by_cases ht : G.Adj v y <;> simp [A,forestAdjMatrix,ht,hm]
    simp_rw [h]
    rw [←sum_filter,filter_mem_eq_inter,univ_inter]
    unfold residualRawTwoWalks hostHits
    change (∑ v ∈ neighbors G y,A z v)=_
    exact forest_adj_degree_card (neighbors G y) G z
  change (∑ v,A x v*forestKernelIterate univ A (forestPointAtom y) 2 v)=_
  simp_rw [h2]
  have h (v : V) : A x v*residualRawTwoWalks G v y =
      if v∈neighbors G x then residualRawTwoWalks G v y else 0 := by
    have hm : v∈neighbors G x↔G.Adj x v := by simp [neighbors,hostHits]
    by_cases ht : G.Adj x v <;> simp [A,forestAdjMatrix,ht,hm]
  simp_rw [h]
  rw [←sum_filter,filter_mem_eq_inter,univ_inter]
  rfl

theorem forest_native_cyclic_omission (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : NoTriangle G) (J : Finset V) (D S : ℝ) (hD : 0≤D) (hS : 0≤S)
    (hDeg : ∀ x,degreeReal G x≤D) (hSimple : ∀ x y,residualSimpleThreePaths G x y≤S)
    (m : ℕ) :
    (∑ g : (Fin (m+3)→V),if Function.Injective g ∧ ∃ i,g i∈J
      then forestCyclicTapeWeight (forestAdjMatrix G) g else 0)≤
      ((m+3:ℕ):ℝ)*(J.card:ℝ)*((S+2*D)*D^m) := by
  apply forest_cyclic_long_omission_from_three (forestAdjMatrix G) J D (S+2*D) hD (by positivity)
  · intro x y
    unfold forestAdjMatrix
    split <;> positivity
  · intro x
    unfold forestHostDegree
    rw [forest_adj_degree_card _ G]
    exact hDeg x
  · intro x y
    rw [forest_adj_kernel_pow_three_eq]
    refine (residualThreeWalks_simple_bound G hTF y x).trans ?_
    split
    · linarith only [hSimple y x,hDeg y,hDeg x]
    · linarith only [hSimple y x,hD]

#print axioms forest_native_cyclic_omission
end
end JSP960.CriticalQuery.FixedSample
