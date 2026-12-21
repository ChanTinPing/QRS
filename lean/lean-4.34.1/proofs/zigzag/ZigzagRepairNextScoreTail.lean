module

public import ZigzagRepairNextScoreLaplace
@[expose] public section

/-! Above a small cutoff, a larger Laplace parameter pays for even
the largest admissible hole weight. Below it, use the normalizer. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition

open Residue Hazard Slots
variable {n b k M : ℕ} {V S D T : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {d : ℝ} {e f : Pair n}


open Filter
open scoped Topology
variable {U : Block n} {T z : ℝ}

private theorem absorb_tail {q u : ℝ} (hq : 0 < q) (hu : 0 ≤ u) :
    exp (u+q)+exp (-(1/q)) ≤ exp (u+2*q) := by
  have le : exp (-(1/q)) ≤ q := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    have hc := mul_le_mul_of_nonneg_left (add_one_le_exp (1/q)) hq.le
    rw [mul_add,mul_one_div_cancel hq.ne',mul_one] at hc
    linarith
  have one := one_le_exp_iff.mpr (show 0 ≤ u+q by positivity)
  rw [show u+2*q = q+(u+q) by ring,exp_add q (u+q)]
  have e := mul_le_mul_of_nonneg_right (add_one_le_exp q) (exp_pos (u+q)).le
  linarith only [le,e,mul_le_mul_of_nonneg_left one hq.le]

theorem tilted_delta (p : Placement V P H b k) (hb : 2 ≤ b) (U : Block n)
    (w : Wide n) (tn : 0 ≤ T) (hz : 1 ≤ z) {q : ℝ} (hq : 0 < q)
    (ov : overhead n b ≤ q/2)
    (cost : (n:ℝ)^(0.4:ℝ) + swingBound n b (z*T) + q/2 + 1/q ≤ z*(q/2)) :
    weighted V P H (fun σ => exp (T * edgeDelta V U P σ)) ≤
      V.card.factorial * exp (mean V P H + 2*q) := by
  let L := (n:ℝ)^(0.4:ℝ) + q/2 - z*(q/2)
  let x (σ : Equiv.Perm V) := T * edgeDelta V U P σ
  let G := good V P H (holeLimit n)
  let u := mean V P H
  let N : ℝ := V.card.factorial
  have nn : 0 ≤ u := by unfold u mean markOdds; positivity
  have np : 0 ≤ N := by unfold N; positivity
  have step (σ : Equiv.Perm V) (hσ : σ ∈ G) : weight H P σ * exp (x σ) ≤
      weight H P σ * exp (q/2) + exp L * exp ((z*T) * edgeDelta V U P σ) := by
    have wn : 0 ≤ weight H P σ := by unfold weight; positivity
    by_cases small : x σ ≤ q/2
    · exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr small) wn).trans
        (le_add_of_nonneg_right (by positivity))
    apply le_add_of_nonneg_of_le (by positivity)
    have wt : weight H P σ ≤ exp ((n:ℝ)^(0.4:ℝ)) := by
      have floor : (holeLimit n:ℝ) ≤ (n:ℝ)^(0.4:ℝ) := by
        unfold holeLimit
        rw [show (0.40:ℝ)=0.4 by norm_num]
        exact Nat.floor_le (by positivity)
      have h : ((internal (rename σ.symm P) ∩ H).card:ℝ) ≤ (n:ℝ)^(0.4:ℝ) :=
        (Nat.cast_le.mpr (mem_filter.mp hσ).2.1).trans floor
      have a := mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log_two_lt_d9])
        (Nat.cast_nonneg (α:=ℝ) (internal (rename σ.symm P) ∩ H).card)
      unfold weight
      conv_lhs => rw [← exp_log (show (0:ℝ)<2 by norm_num),← exp_natCast_mul]
      exact exp_le_exp.mpr (by linarith)
    refine (mul_le_mul_of_nonneg_right wt (exp_pos _).le).trans ?_
    rw [← exp_add,← exp_add,exp_le_exp,mul_assoc z T]
    unfold L
    change _ ≤ _ + z * x σ
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr (not_le.mp small).le)]
  have total := moment_delta p hb U (mul_nonneg (zero_le_one.trans hz) tn)
  have tail : exp L * (∑ σ ∈ G, exp ((z*T) * edgeDelta V U P σ)) ≤ N * exp (-(1/q)) := by
    have e := (sum_le_sum_of_subset_of_nonneg (subset_univ G) fun σ _ _ =>
      (exp_pos ((z*T)*edgeDelta V U P σ)).le).trans total
    refine (mul_le_mul_of_nonneg_left e (exp_pos L).le).trans ?_
    rw [←mul_assoc,←exp_add,mul_comm]
    unfold L
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [cost])) np
  have base : (∑ σ ∈ G, weight H P σ) * exp (q/2) ≤ N * exp (u+q) := by
    refine (mul_le_mul_of_nonneg_right (normalizer_upper p w) (exp_pos _).le).trans ?_
    rw [mul_assoc,←exp_add]
    unfold u
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [ov])) np
  have t := sum_le_sum step
  rw [sum_add_distrib,←sum_mul,←mul_sum] at t
  refine (t.trans (add_le_add base tail)).trans ?_
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (absorb_tail hq nn) np

#print axioms tilted_delta
end Response.Zigzag.Replica.FibreRepair.Transition