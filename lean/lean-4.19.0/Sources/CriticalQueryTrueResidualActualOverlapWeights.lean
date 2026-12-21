module

public import CriticalQueryTrueResidualVariance
public import Mathlib.Data.Nat.Choose.Cast
public import CriticalQueryTrueResidualForestActualHoleAnchorTail
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def residualCoverageExcess (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (z : V) : ℕ :=
  (hostHits G z P).card-1

theorem residual_overcount_equals_excess_rows
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (x : V) :
    residualOvercount G P x=∑ z∈neighbors G x,residualCoverageExcess G P z := by
  classical
  unfold residualOvercount residualCoverageExcess
  rw [←twoStep_incidence G (neighbors G x) P]
  let N := neighbors G x
  let n := fun z=>(hostHits G z P).card
  have hN : (N∩neighborUnion G univ P).card = ∑ z∈N,if 0<n z then (1:ℕ) else 0 := by
    have h : N∩neighborUnion G univ P=N.filter (fun z=>0<n z) := by
      ext z
      simp only [mem_inter,mem_filter]
      apply and_congr_right
      intro hz
      change z∈neighborUnion G univ P ↔ 0<(hostHits G z P).card
      rw [card_pos]
      constructor
      · intro hz
        unfold neighborUnion at hz
        obtain ⟨y,hy,hz⟩:=mem_biUnion.mp hz
        exact ⟨y,mem_filter.mpr ⟨hy,(mem_filter.mp hz).2.symm⟩⟩
      · rintro ⟨y,hy⟩
        unfold neighborUnion
        exact mem_biUnion.mpr ⟨y,(mem_filter.mp hy).1,mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.symm⟩⟩
    rw [h,card_filter]
  change (∑ z∈N,n z)-(N∩neighborUnion G univ P).card=∑ z∈N,(n z-1)
  rw [hN,←sum_tsub_distrib]
  · apply sum_congr rfl
    intro z _
    by_cases h : 0<n z <;> simp [h]
    · omega
  · intro z _
    split <;> omega

theorem residual_coverage_excess_bounds (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V)
    (B : ℕ) (hB : ∀ x y,x≠y → (hostHits G x (neighbors G y)).card≤B) :
    (∑ z,residualCoverageExcess G P z)≤P.card.choose 2*B ∧
    (∑ z,(residualCoverageExcess G P z)^2)≤2*(P.card.choose 2*B) := by
  have hh (n : ℕ) : (n-1)≤n.choose 2 ∧ (n-1)^2≤2*n.choose 2 := by
    cases n with
    | zero => decide
    | succ n =>
      have hE : 2*(n+1).choose 2=(n+1)*n := by
        have h : ((n+1).choose 2:ℝ)=((n+1:ℕ):ℝ)*((n+1:ℕ)-1)/2 := Nat.cast_choose_two ℝ (n+1)
        push_cast at h
        have he : (2:ℝ)*((n+1).choose 2:ℝ)=((n+1:ℕ):ℝ)*(n:ℝ) := by push_cast; nlinarith
        exact_mod_cast he
      have h0 : n≤n*n := by
        cases n with
        | zero => simp
        | succ a =>
          exact (one_mul (a+1)).symm.le.trans (Nat.mul_le_mul_right (a+1) (Nat.succ_le_succ (Nat.zero_le _)))
      simp only [Nat.add_sub_cancel]
      constructor
      · nlinarith only [hE,h0]
      · nlinarith only [hE,h0]
  have hT := residual_total_pairs_of_neighbor_lists G P B hB
  refine ⟨(sum_le_sum fun i _=>(hh _).1).trans hT,?_⟩
  calc
    _ ≤ ∑ z,2*(hostHits G z P).card.choose 2 := sum_le_sum (fun i _=>(hh _).2)
    _ ≤ _ := by rw [←mul_sum]; exact Nat.mul_le_mul_left 2 hT

end
end JSP960.CriticalQuery.FixedSample

