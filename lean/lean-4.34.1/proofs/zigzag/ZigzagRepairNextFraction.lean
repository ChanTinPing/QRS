module

public import ZigzagProfileTests
@[expose] public section

/-! A fractional-power threshold test. The ratio of two graph masses
is evaluated directly on the ambient graph. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness
open Filter
open scoped Topology
variable {x f : ℕ} {V : Block n} {P : Finset (Block n)} {θ β H v : ℝ}


theorem patch_rescale (P : Finset (Block n)) (V : Block n) (b : ℕ) (θ β v : ℝ)
    (G : Graph n) (proper : Disjoint G.val (internal P)) :
    patchTerm P V b (v*θ) (v*β) G = exp (v*log (patchTerm P V b θ β G)) := by
  rw [patchTerm_eq,patchTerm_eq,ite_eq_left proper,ite_eq_left proper]
  unfold patchWeight sparseWeight
  rw [log_exp]
  congr 1
  ring

theorem patch_fractional (P : Finset (Block n)) (V : Block n) (b : ℕ)
    (θ β L u : ℝ) (up : 0 ≤ u) :
    let v := 1+u
    let T := singleMass P V b θ β
    let U := singleMass P V b (v*θ) (v*β)
    1 - finiteMean (clipped P V b θ β (fun G => patchDensity P V b θ β G ≤ exp L)) ≤
      exp (log U - v*log T - u*L) := by
  intro v T U
  let c := exp (-v*log T - u*L)
  have t : 0 < T := graphMass_pos _ _ _
  have a : 0 < U := graphMass_pos _ _ _
  let A (G : Graph n) := patchDensity P V b θ β G ≤ exp L
  have p (G : Graph n) :
      patchDensity P V b θ β G - clipped P V b θ β A G ≤ c * patchTerm P V b (v*θ) (v*β) G := by
    by_cases h : A G
    · rw [clipped,ite_eq_left h,sub_self,patchTerm_eq]
      unfold c patchWeight sparseWeight
      split <;> positivity
    rw [clipped,ite_eq_right h,sub_zero]
    have l : exp L < patchDensity P V b θ β G := not_le.mp h
    have proper : Disjoint G.val (internal P) := by
      by_contra bad
      rw [patchDensity,patchTerm_eq,ite_eq_right bad,zero_div] at l
      exact (exp_pos _).not_gt l
    have m : 0 < patchTerm P V b θ β G := by
      rw [patchTerm_eq,ite_eq_left proper]
      exact exp_pos _
    change exp L < patchTerm P V b θ β G / T at l
    have q := log_lt_log (exp_pos L) l
    rw [log_exp,log_div m.ne' t.ne'] at q
    rw [patch_rescale _ _ _ _ _ _ _ proper]
    change patchTerm P V b θ β G / T ≤ exp (-v*log T-u*L) * _
    rw [←exp_add,←log_le_log_iff (div_pos m t) (exp_pos _),log_div m.ne' t.ne',log_exp]
    unfold v
    linarith only [mul_le_mul_of_nonneg_left q.le up]
  have r := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) fun G _ => p G)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Graph n)))
  rw [sum_sub_distrib,sub_div,←mul_sum,mul_div_assoc] at r
  change finiteMean (patchDensity P V b θ β) - finiteMean (clipped P V b θ β A) ≤
    c * finiteMean (patchTerm P V b (v*θ) (v*β)) at r
  rw [patchDensity_mean,patchTerm_mean] at r
  refine r.trans_eq ?_
  unfold c
  rw [show log U - v*log T - u*L = (-v*log T - u*L)+log U by ring,exp_add,exp_log a]

#print axioms patch_fractional
end Witness

end Response.Zigzag.Replica.FibreRepair
