module

public import SATReverseThreshold
@[expose] public section

/-! # The literal finite counting interpretation of the 3-SAT probability

The sample space consists of labelled formulas. Its denominator is eventually
positive for every clause count with finite limiting density; this rules out
any accidental use of the convention for division by zero. The numerator
requires a single assignment that satisfies a literal in every clause.
-/
noncomputable section
namespace Response.SATModel
open Filter Topology
open scoped Classical BigOperators

def admissibleCount (u : Bool) (n m : ℕ) : ℕ :=
  (Finset.univ.filter fun F : Formula n m => admissible u F).card

def solvedCount (u : Bool) (n m : ℕ) : ℕ :=
  (Finset.univ.filter fun F : Formula n m => admissible u F ∧
    ∃ σ : Fin n → Bool, ∀ i : Fin m, ∃ j : Fin 3, σ (F i j).1 = (F i j).2).card

theorem conditionMass_count (u : Bool) (n m : ℕ) :
    conditionMass u n m = (admissibleCount u n m : ℝ) / Fintype.card (Formula n m) := by
  unfold conditionMass admissibleCount
  simp only [Fintype.expect_eq_sum_div_card, test, Finset.sum_boole]

theorem properSat_count (u : Bool) (n m : ℕ) :
    properSat u n m = (solvedCount u n m : ℝ) / admissibleCount u n m := by
  unfold properSat
  rw [conditionMass_count, Fintype.expect_eq_sum_div_card]
  simp only [opt_eq_zero_iff, satisfiable, test, Finset.sum_boole, solvedCount]
  by_cases h : Fintype.card (Formula n m) = 0
  · let _ : IsEmpty (Formula n m) := Fintype.card_eq_zero_iff.mp h
    simp [admissibleCount]
  exact div_div_div_cancel_right₀ (show (Fintype.card (Formula n m) : ℝ) ≠ 0 by exact_mod_cast h) _ _

theorem admissibleCount_eventually_positive {a : ℝ} {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n : ℝ)/n) atTop (𝓝 a)) (u : Bool) :
    ∀ᶠ n in atTop, 0 < admissibleCount u n (m n) := by
  have hf : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 216, hm.eventually (gt_mem_nhds (lt_add_one a)),
    hf.eventually (eventually_ge_atTop (27*(a+1)))] with n hn hm' hc
  have hp : 0 < (n : ℝ) := by exact_mod_cast show 0 < n by omega
  have ha := ((div_lt_iff₀ hp).mp hm').le
  have hb : 27*(m n : ℝ) ≤ (n : ℝ)^2 := by
    have h' := mul_le_mul_of_nonneg_right hc hp.le
    linarith
  have hh := (Real.exp_pos _).trans_le (conditionMass_pos hn (by exact_mod_cast hb) ha u)
  rw [conditionMass_count] at hh
  by_contra! h
  simp [Nat.eq_zero_of_le_zero h] at hh

#print axioms properSat_count
#print axioms admissibleCount_eventually_positive
end Response.SATModel
