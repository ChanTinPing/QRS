module

public import CriticalQueryTrueResidualForestNativeRingShortFive
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_residual_three_exact_off_edge (G : SimpleGraph V) [DecidableRel G.Adj]
    (x z : V) (hne : x≠z) (hAdj : ¬G.Adj x z) :
    residualThreeWalks G x z=residualSimpleThreePaths G x z := by
  unfold residualThreeWalks residualSimpleThreePaths
  rw [ite_eq_right hne]
  have hx : x∉neighbors G z := by
    simp only [neighbors,hostHits,mem_filter,mem_univ,true_and]
    exact fun h=>hAdj (G.symm.symm _ _ h)
  rw [erase_eq_of_notMem hx]
  apply sum_congr rfl
  intro u hu
  unfold residualRawTwoWalks
  rw [erase_eq_of_notMem]
  intro hz
  exact hAdj ((mem_filter.mp (mem_filter.mp hz).1).2)

theorem forest_native_C5_as_three_paths (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : NoTriangle G) :
    forestInjectiveCycleWeight (n:=5) (forestAdjMatrix G)=
      ∑ a,∑ d,residualSimpleThreePaths G a d*codegreeOff G d a := by
  rw [forest_native_C5_as_walk_product G hTF]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro d hd
  by_cases hEq : a=d
  · subst d
    rw [residualThreeWalks_self_zero G hTF]
    simp [codegreeOff]
  have he : codegreeOff G d a=residualRawTwoWalks G d a := by
    simp [codegreeOff,residualRawTwoWalks,Ne.symm hEq]
  rw [he]
  by_cases h : G.Adj a d
  · have hZ : hostHits G d (neighbors G a)=∅ := by
      ext v
      simp only [hostHits,neighbors,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      exact fun hV=>hTF a d v h hV.1 hV.2
    simp [residualRawTwoWalks,hZ]
  · rw [forest_residual_three_exact_off_edge G a d hEq h]

theorem forest_short_cycle_uniform_p3_bracket (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : NoTriangle G) (L U : ℝ)
    (hP : ∀ a d,a≠d→L≤residualSimpleThreePaths G a d ∧ residualSimpleThreePaths G a d≤U) :
    (L*(∑ a,degreeReal G a)≤forestInjectiveCycleWeight (n:=4) (forestAdjMatrix G) ∧
      forestInjectiveCycleWeight (n:=4) (forestAdjMatrix G)≤U*(∑ a,degreeReal G a)) ∧
    (L*(∑ a,∑ d,codegreeOff G d a)≤forestInjectiveCycleWeight (n:=5) (forestAdjMatrix G) ∧
      forestInjectiveCycleWeight (n:=5) (forestAdjMatrix G)≤U*(∑ a,∑ d,codegreeOff G d a)) := by
  rw [forest_native_C4_as_three_paths G,forest_native_C5_as_three_paths G hTF]
  constructor
  · constructor
    · simp_rw [mul_sum]
      apply sum_le_sum
      intro a ha
      simp only [degreeReal]
      rw [←nsmul_eq_mul',←sum_const]
      apply sum_le_sum
      intro d hd
      exact (hP a d (G.ne_of_adj (mem_filter.mp hd).2)).1
    · simp_rw [mul_sum]
      apply sum_le_sum
      intro a ha
      simp only [degreeReal]
      rw [←nsmul_eq_mul',←sum_const]
      apply sum_le_sum
      intro d hd
      exact (hP a d (G.ne_of_adj (mem_filter.mp hd).2)).2
  · constructor
    · simp_rw [mul_sum]
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro d hd
      by_cases he : a=d
      · subst d; simp [codegreeOff]
      · exact mul_le_mul_of_nonneg_right (hP a d he).1 (residual_codegreeOff_nonneg G d a)
    · simp_rw [mul_sum]
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro d hd
      by_cases he : a=d
      · subst d; simp [codegreeOff]
      · exact mul_le_mul_of_nonneg_right (hP a d he).2 (residual_codegreeOff_nonneg G d a)

theorem forest_off_codegree_degree_factorial (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ a,∑ d,codegreeOff G d a)=∑ x,degreeReal G x*(degreeReal G x-1) := by
  let A := forestAdjMatrix G
  have hTwo (d a : V) : residualRawTwoWalks G d a=∑ e,A d e*A a e := by
    unfold residualRawTwoWalks
    calc
      _ = ∑ e∈neighbors G a,A d e := (forest_adj_degree_card (neighbors G a) G d).symm
      _ = _ := by
        rw [show neighbors G a=univ.filter (G.Adj a) from rfl,sum_filter]
        apply sum_congr rfl
        intro e he
        unfold A forestAdjMatrix
        by_cases hh : G.Adj a e <;> simp [hh]
  have hDiag (a : V) : residualRawTwoWalks G a a=degreeReal G a := by
    unfold residualRawTwoWalks degreeReal
    have he : hostHits G a (neighbors G a)=neighbors G a := by
      ext e
      simp only [hostHits,neighbors,mem_filter,mem_univ,true_and,and_self]
    rw [he]
  have hf (d a : V) : codegreeOff G d a=residualRawTwoWalks G d a-(if d=a then degreeReal G a else 0) := by
    by_cases h : d=a
    · subst d; simp [codegreeOff,hDiag]
    · simp [codegreeOff,residualRawTwoWalks,h]
  have hSum : (∑ a,∑ d,residualRawTwoWalks G d a)=∑ x,(degreeReal G x)^2 := by
    simp_rw [hTwo]
    calc
      _ = ∑ a,∑ e,∑ d,A d e*A a e := sum_congr rfl (fun _ _=>sum_comm)
      _ = ∑ e,∑ a,∑ d,A d e*A a e := sum_comm
      _ = _ := by
        have hR (e : V) : (∑ d,A d e)=degreeReal G e := by
          have hsym (d : V) : A d e=A e d := by unfold A forestAdjMatrix; rw [G.adj_comm d e]
          simp_rw [hsym]
          exact forest_adj_degree_card univ G e
        simp_rw [←sum_mul,hR,←mul_sum,hR,pow_two]
  simp only [hf,sum_sub_distrib,Finset.sum_ite_eq',mem_univ,ite_true,hSum]
  rw [←sum_sub_distrib]
  exact sum_congr rfl (fun _ _=>by ring)

#print axioms forest_off_codegree_degree_factorial
#print axioms forest_short_cycle_uniform_p3_bracket
end
end JSP960.CriticalQuery.FixedSample
