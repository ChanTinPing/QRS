module

public import CriticalQueryTrueResidualActualOverlapWeights
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Use degree on the diagonal and physical codegree off the diagonal.
This pays large overlaps at a few coverage sites much more cheaply than
multiplying the largest row by the total exposure. -/
theorem residual_nonnegative_adj_energy
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V→ℝ) (hw : ∀ z,0≤w z)
    (Δ B : ℕ) (hΔ : ∀ x,(neighbors G x).card≤Δ)
    (hB : ∀ x y,x≠y → (hostHits G x (neighbors G y)).card≤B) :
    (∑ x,(∑ z∈neighbors G x,w z)^2) ≤
      (Δ:ℝ)*(∑ z,(w z)^2)+(B:ℝ)*(∑ z,w z)^2 := by
  classical
  let A := fun x z=>if G.Adj x z then (1:ℝ) else 0
  let C := fun x y=>((hostHits G x (neighbors G y)).card:ℝ)
  have hC (x y : V) : (∑ z,A z x*A z y)=C x y := by
    unfold A C
    simp only [neighbors,hostHits,card_filter,Nat.cast_sum]
    rw [sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases hx : G.Adj x z <;> by_cases hy : G.Adj y z <;>
      simp [hx,hy,G.adj_comm z x,G.adj_comm z y]
  have hW (x : V) : (∑ z∈neighbors G x,w z)=∑ z,A x z*w z := by
    simp only [neighbors,hostHits,A,sum_filter]
    simp only [ite_mul,one_mul,zero_mul]
  have hSum : (∑ x,(∑ z∈neighbors G x,w z)^2)=∑ a,∑ b,C a b*w a*w b := by
    simp_rw [hW,pow_two,sum_mul]
    conv_lhs => rw [sum_comm]
    apply sum_congr rfl
    intro a _
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    rw [←hC,sum_mul,sum_mul]
    apply sum_congr rfl
    intro x _
    ring
  have hCd (x : V) : C x x≤Δ := by
    unfold C
    simp only [neighbors,hostHits,filter_filter,and_self] at *
    exact_mod_cast hΔ x
  rw [hSum]
  calc
    _ ≤ ∑ a,∑ b,((if a=b then (Δ:ℝ) else 0)+B)*w a*w b := by
      apply sum_le_sum
      intro a _
      apply sum_le_sum
      intro b _
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right _ (hw a)) (hw b)
      by_cases he : a=b
      · subst b
        exact (hCd a).trans (by simp)
      · rw [ite_eq_right he,zero_add]
        unfold C
        exact_mod_cast hB a b he
    _ = _ := by
      simp only [add_mul,sum_add_distrib]
      have hd (a : V) :
          (∑ b,(if a=b then (Δ:ℝ) else 0)*w a*w b)= (Δ:ℝ)*(w a)^2 := by
        simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
        ring
      simp_rw [hd,←mul_sum,pow_two]
      have hh : (∑ x,(B:ℝ)*w x*∑ i,w i)= (∑ x,(B:ℝ)*w x)*(∑ i,w i) := by rw [sum_mul]
      rw [hh,←mul_sum]
      ring

theorem residual_overcount_square_codegree_bound
    (G : SimpleGraph V) [DecidableRel G.Adj] (U P : Finset V)
    (Δ B : ℕ) (hΔ : ∀ x,(neighbors G x).card≤Δ)
    (hB : ∀ x y,x≠y → (hostHits G x (neighbors G y)).card≤B) :
    (∑ x∈U,(residualOvercount G P x:ℝ)^2) ≤
      2*(Δ:ℝ)*(P.card.choose 2*B:ℕ)+(B:ℝ)*(P.card.choose 2*B:ℕ)^2 := by
  let w := fun z=>(residualCoverageExcess G P z:ℝ)
  have hE (x : V) : (residualOvercount G P x:ℝ)=∑ z∈neighbors G x,w z := by
    rw [residual_overcount_equals_excess_rows,Nat.cast_sum]
  simp_rw [hE]
  have h0 := sum_le_sum_of_subset_of_nonneg (subset_univ U)
    (fun x _ _=>sq_nonneg (∑ z∈neighbors G x,w z))
  have h := residual_nonnegative_adj_energy G w (fun _=>Nat.cast_nonneg _) Δ B hΔ hB
  have hC := residual_coverage_excess_bounds G P B hB
  have h1 : ∑ z,w z≤(P.card.choose 2*B:ℕ) := by
    unfold w
    exact_mod_cast hC.1
  have h2 : ∑ z,(w z)^2≤2*(P.card.choose 2*B:ℕ) := by
    unfold w
    exact_mod_cast hC.2
  exact (h0.trans (h.trans (add_le_add (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _=>Nat.cast_nonneg _) h1 2)
        (Nat.cast_nonneg _))))).trans_eq (by ring)

end
end JSP960.CriticalQuery.FixedSample

