module

public import CriticalQueryTrueResidualActualNativeLateRMS
public import CriticalQueryTrueResidualForestActualOriginalDensityDegree
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem true_residual_closed_hole_row_loss (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (B : ℝ) (hB : ∀ u v,u≠v → codegreeOff G u v≤B)
    (x : V) (hx : x∈residualClosedHole G univ P) :
    degreeReal G x-(P.card:ℝ)*B≤((hostHits G x (residualClosedHole G univ P)).card:ℝ) ∧
      ((hostHits G x (residualClosedHole G univ P)).card:ℝ)≤degreeReal G x := by
  have hN : neighbors G x∩P=∅ := by
    ext y
    simp only [not_mem_empty,iff_false]
    intro hy
    have hY := mem_inter.mp hy
    obtain ⟨_,_,h⟩ := (mem_residualClosedHole_iff G univ P x).mp hx
    exact h y hY.2 (mem_filter.mp hY.1).2
  have he := residual_degree_real_decomposition G P 0 0 x hx
  simp only [zero_mul,sub_zero,hN,empty_sdiff,card_empty,Nat.cast_zero] at he
  have hT : (∑ y∈P,codegreeOff G y x)≤(P.card:ℝ)*B := by
    have h := sum_le_sum (s:=P) (fun y hy=>hB y x (by
      intro hE
      exact ((mem_residualClosedHole_iff G univ P x).mp hx).2.1 (hE ▸ hy)))
    simpa only [sum_const,nsmul_eq_mul] using h
  constructor
  · linarith only [he,hT,(show (0:ℝ) ≤ (residualOvercount G P x : ℝ) by positivity)]
  · unfold degreeReal neighbors
    have hs : hostHits G x (residualClosedHole G univ P)⊆hostHits G x univ :=
      filter_subset_filter _ (subset_univ _)
    exact Nat.cast_le.mpr (card_le_card hs)

theorem true_residual_closed_hole_size (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (Δ : ℕ) (hΔ : ∀ x,(neighbors G x).card≤Δ) :
    Fintype.card V≤(residualClosedHole G univ P).card+P.card*(Δ+1) := by
  let T := P ∪ P.biUnion (neighbors G)
  have ht : T.card≤P.card*(Δ+1) := by
    have h0 := card_union_le P (P.biUnion (neighbors G))
    have h1 : (P.biUnion (neighbors G)).card ≤ ∑ _x ∈ P, Δ := (card_biUnion_le (s:=P) (t:=neighbors G)).trans
      (sum_le_sum (s:=P) (fun x _=>hΔ x))
    rw [sum_const,nsmul_eq_mul] at h1
    unfold T
    refine h0.trans ((Nat.add_le_add_left h1 _).trans_eq ?_)
    rw [Nat.mul_succ]
    change P.card + P.card * Δ = P.card * Δ + P.card
    exact Nat.add_comm _ _
  have he : residualClosedHole G univ P=univ\T := by
    ext x
    rw [mem_residualClosedHole_iff]
    simp only [mem_univ,mem_sdiff,true_and,T,mem_union,mem_biUnion,not_or,not_exists,not_and]
    simp [neighbors,hostHits,G.adj_comm]
  rw [he]
  have hs := card_sdiff_add_card_eq_card (subset_univ T)
  rw [card_univ] at hs
  omega

theorem true_residual_mean_row_window (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (B d κ : ℝ)
    (hB : ∀ u v,u≠v → codegreeOff G u v≤B)
    (hReg : ∀ x,(1-κ)*d≤degreeReal G x ∧ degreeReal G x≤(1+κ)*d)
    (hLoss : (P.card:ℝ)*B≤κ*d)
    (hU : (0:ℝ)<((residualClosedHole G univ P).card:ℝ)) :
    let U := residualClosedHole G univ P
    (∀ x∈U,(1-2*κ)*d≤forestHostDegree U (forestAdjMatrix G) x ∧
      forestHostDegree U (forestAdjMatrix G) x≤(1+κ)*d) ∧
    (1-2*κ)*d≤forestActualMeanDegree U G ∧
      forestActualMeanDegree U G≤(1+κ)*d := by
  dsimp only
  let U := residualClosedHole G univ P
  have hRow (x : V) (hx : x∈U) :
      (1-2*κ)*d≤forestHostDegree U (forestAdjMatrix G) x ∧
      forestHostDegree U (forestAdjMatrix G) x≤(1+κ)*d := by
    unfold forestHostDegree
    simp only [forest_adj_degree_card]
    change (1-2*κ)*d≤((hostHits G x U).card:ℝ) ∧
      ((hostHits G x U).card:ℝ)≤(1+κ)*d
    have h := true_residual_closed_hole_row_loss G P B hB x hx
    constructor
    · linarith only [h.1,(hReg x).1,hLoss]
    · exact h.2.trans (hReg x).2
  refine ⟨hRow,?_,?_⟩
  · have h := sum_le_sum (s:=U) (fun x hx=>(hRow x hx).1)
    rw [sum_const,nsmul_eq_mul,forest_actual_mean_degree_eq U G hU] at h
    exact le_of_mul_le_mul_left h hU
  · have h := sum_le_sum (s:=U) (fun x hx=>(hRow x hx).2)
    rw [sum_const,nsmul_eq_mul,forest_actual_mean_degree_eq U G hU] at h
    exact le_of_mul_le_mul_left h hU

#print axioms true_residual_mean_row_window
end
end JSP960.CriticalQuery.FixedSample

