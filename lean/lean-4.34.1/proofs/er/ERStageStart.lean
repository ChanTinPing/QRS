module

public import ERStageCost
public import Mathlib.NumberTheory.Harmonic.Bounds
@[expose] public section

/-! Initial reference cost and a harmonic bound for all the stage
boundary terms, including a fixed reserve of hidden pairs. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph
open scoped Classical Topology

variable {X : Type} [Fintype X] (μ : Probe.Law X) {b h : ℕ}

theorem cost_start (P : Stages X b h) (s : ℕ) :
    cost μ P s ≤ (2*(s*b:ℕ):ℝ) * log (2*(s*b:ℕ):ℝ) := by
  let m := s*b
  have count : Fintype.card (ObservedPairs m h) ≤ (2*m)^(2*m) := by
    have surj : Function.Surjective (observedPairs (m:=m) h) := by
      rintro ⟨_,e,rfl⟩
      exact ⟨e,rfl⟩
    refine (Fintype.card_le_of_surjective _ surj).trans ?_
    rw [Fintype.card_perm]
    change (Fintype.card (Fin m × Bool)).factorial ≤ _
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
      mul_comm m 2]
    exact Nat.factorial_le_pow _
  have bound : log (Fintype.card (ObservedPairs m h):ℝ) ≤
      (2*(m:ℝ)) * log (2*m:ℝ) := by
    have z := Real.log_le_log (by positivity : 0 < (Fintype.card (ObservedPairs m h):ℝ))
      (show (Fintype.card (ObservedPairs m h):ℝ) ≤ ((2*m)^(2*m):ℕ) by exact_mod_cast count)
    push_cast at z
    rw [log_pow] at z
    push_cast at z
    exact z
  unfold cost
  refine (Probe.mono (tags μ s) (g:=fun _ => log (Fintype.card (ObservedPairs m h):ℝ))
    (fun z => ?_)).trans ((avg_const _ _).le.trans bound)
  apply sub_le_self
  unfold entropy
  rw [← sum_neg_distrib]
  exact sum_nonneg fun a _ => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
    ((P s z).nonneg a) (log_nonpos ((P s z).nonneg a) ((single_le_sum (f:=(P s z).w) (fun x _ => (P s z).nonneg x) (mem_univ a)).trans_eq (P s z).total)))

theorem boundary_sum (s T : ℕ) (hb : 0 < b) (hs : h+2*b ≤ s*b) :
    (∑ t ∈ range T, singleBoundary ((s+t)*b-h-b) b (2*h)) ≤
      (2*h+4*b:ℝ) * (1+log T) := by
  have up : (∑ t ∈ range T, ((t:ℝ)+1)⁻¹) ≤ 1 + log T := by
    simpa only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,
      Nat.cast_one,Rat.cast_add,Rat.cast_one] using harmonic_le_one_add_log T
  refine le_trans ?_ (mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ (2*h+4*b:ℝ)))
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  have ht : (t+1)*b ≤ ((s+t)*b-h-b)+1 := by rw [Nat.add_mul s, Nat.succ_mul]; omega
  unfold singleBoundary
  push_cast
  rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  have he : ((t:ℝ)+1)*b ≤ (((s+t)*b-h-b:ℕ):ℝ)+1 := by exact_mod_cast ht
  nlinarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2*h+4*b:ℝ))]

#print axioms cost_start
#print axioms boundary_sum
end Response.ERLower.Macro
