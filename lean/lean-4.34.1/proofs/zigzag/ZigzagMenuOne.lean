module

public import ZigzagMenuCollisions
@[expose] public section

/-! A clean matching itself attains almost all of the log weight.
The entropy price is bounded by the expected number of omitted labels. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Tilt
variable {n a : ℕ} {K p : ℝ}

theorem powerset_sum {I : Type} (S : Finset I) (p : ℝ) :
    ∑ U ∈ S.powerset, p^(S.card-U.card) = (1+p)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_powerset_insert hi,card_insert_of_notMem hi,pow_succ,← ih,mul_add,mul_one,sum_mul]
    conv_rhs => rw [add_comm]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro U hU
      have := card_le_card (mem_powerset.mp hU)
      rw [show S.card+1-U.card = S.card-U.card+1 by omega,pow_succ]
    apply sum_congr rfl
    intro U hU
    rw [card_insert_of_notMem (fun h => hi (mem_powerset.mp hU h)),Nat.add_sub_add_right]

theorem cost_subset (hk : Bracket n a K) (hp : 0 < Tilt.price n a)
    (r s : ℕ) (h : fits n a s) (hr : r ≤ s) :
    termWeight n a K r ≤ (Tilt.price n a)⁻¹^(s-r) * termWeight n a K s := by
  induction s, hr using Nat.le_induction with
  | base => simp
  | succ s hr ih =>
    refine (ih (fits_before h)).trans ?_
    rw [show s+1-r=s-r+1 by omega,pow_succ,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [le_inv_mul_iff₀ hp]
    exact term_ratio hk h

theorem one_clean (hk : Bracket n a K) (hp : 0 < Tilt.price n a)
    (T : Finset (Label n a)) (hs : fits n a T.card) :
    value (weight K) T ≤ log (termWeight n a K T.card) + T.card / Tilt.price n a := by
  have he : partition (weight K) T ≤
      (1+(Tilt.price n a)⁻¹)^T.card * termWeight n a K T.card := by
    rw [as_sum,← powerset_sum T,sum_mul]
    apply sum_le_sum
    intro U hU
    unfold weight
    split
    · exact cost_subset hk hp _ _ hs (card_le_card (mem_powerset.mp hU))
    unfold termWeight
    positivity
  have ht : 0 < 1+(Tilt.price n a)⁻¹ := by positivity
  have hw : 0 < termWeight n a K T.card := exp_pos _
  have hl := log_le_log ((pack n a K).positive T) he
  rw [log_mul (by positivity) hw.ne',log_pow] at hl
  unfold value
  rw [div_eq_mul_inv]
  linarith only [hl,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos ht) (Nat.cast_nonneg (α:=ℝ) T.card)]

#print axioms one_clean
end Response.Zigzag.Replica.MenuAnchor
