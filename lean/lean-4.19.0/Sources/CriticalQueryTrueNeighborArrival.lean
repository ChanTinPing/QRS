module

public import CriticalQueryTrueBatchKernel
public import CriticalQueryTrueOldTriples
public import CriticalQueryNearTimeTriples
@[expose] public section

/-!
# Actual per-step factorial budget before the target host label's own batch
Ordinary parents x≠w use at most the real codegree(w,x) possible sites.
A root restart contributes only one possible success at the uniform
unseen-root rate. These are compatible with the same deterministic rate
cap, even though the scheduler chooses which kind of step adaptively.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def uniformRootLaw (U : Finset V) (hU : U.Nonempty) : FiniteLaw V where
  mass x := if x∈U then 1/(U.card:ℝ) else 0
  nonneg x := by split <;> positivity
  total := by
    simp only [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    have hN : (U.card:ℝ)≠0 := by exact_mod_cast (card_pos.mpr hU).ne'
    calc
      _ = (U.card:ℝ)/U.card := by ring
      _ = 1 := div_self hN

theorem true_root_neighbor_factorial (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (hU : U.Nonempty) (w : V) (j : ℕ) :
    pathMean (uniformRootLaw U hU)
      (fun x => (((if G.Adj w x then 1 else 0):ℕ).choose j:ℝ))≤
      expCoeff ((hostHits G w U).card/(U.card:ℝ)) j := by
  cases j with
  | zero =>
    simp only [Nat.choose_zero_right,Nat.cast_one,pathMean,mul_one,(uniformRootLaw U hU).total,
      expCoeff,pow_zero,Nat.factorial_zero,div_one,le_refl]
  | succ j =>
    cases j with
    | zero =>
      simp only [Nat.zero_add,Nat.choose_one_right,expCoeff,pow_one,Nat.factorial_succ,Nat.factorial_zero,
        Nat.mul_one,div_one,Nat.cast_one]
      unfold pathMean
      simp only [uniformRootLaw,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
      have hh' (x : V) : (if x∈U then (1:ℝ)/U.card else 0) * (if G.Adj w x then 1 else 0) =
          if x∈hostHits G w U then (1:ℝ)/U.card else 0 := by
        by_cases hx : x∈U <;> by_cases ha : G.Adj w x <;>
          simp [hostHits,hx,ha]
      change (∑ x, (if x∈U then (1:ℝ)/U.card else 0) * (if G.Adj w x then 1 else 0)) ≤ _
      simp_rw [hh']
      rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
      simp [div_eq_mul_inv, mul_comm]
    | succ j =>
      have hz (x : V) : (((if G.Adj w x then 1 else 0):ℕ).choose (j+1+1):ℝ)=0 := by
        by_cases hx : G.Adj w x <;> simp [hx,Nat.choose_eq_zero_of_lt,show 1<j+1+1 by omega]
      simpa only [hz,pathMean,mul_zero,sum_const_zero] using
        expCoeff_nonneg ((hostHits G w U).card/(U.card:ℝ)) (by positivity) (j+1+1)

theorem true_pop_neighbor_factorial (G : SimpleGraph V) [DecidableRel G.Adj]
    (x w : V) (hxw : x≠w) (U : Finset V) (k : ℕ) (hk : k≤U.card) (j : ℕ)
    (B : ℝ) (hcode : codegreeOff G x w≤B) :
    pathMean (trueReadSubset U k hk (hostHits G x U))
      (fun H => ((H∩neighbors G w).card.choose j:ℝ))≤
      expCoeff (B*((k:ℝ)/U.card)) j := by
  rw [trueReadSubset,pathMean_mapLaw]
  rw [pathMean_sliceLaw]
  simpa only [Function.comp_def,inter_assoc,expCoeff] using
    true_neighbor_arrival_factorial_cap G U x w hxw B hcode k j hk

/-- Common step envelope: a scheduler can mix operations without losing
the factorial bound, since the same bound holds on each observed branch. -/
theorem expCoeff_mono (r s : ℝ) (hr : 0≤r) (hrs : r≤s) (j : ℕ) :
    expCoeff r j≤expCoeff s j := by
  unfold expCoeff
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hr hrs _) (by positivity)

#print axioms true_root_neighbor_factorial
#print axioms true_pop_neighbor_factorial
end
end JSP960.CriticalQuery.FixedSample
