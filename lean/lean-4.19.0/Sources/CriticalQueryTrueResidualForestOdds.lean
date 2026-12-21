module

public import CriticalQueryReferenceVetoWeight
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

def presentCoordinates (b : E→Bool) : ℕ := (univ.filter (fun e=>b e=true)).card

theorem reference_bitField_odds_factor (q : ℝ) (hp : 0≤q) (hq : q<1)
    (b : E→Bool) :
    (bitField q hp hq.le).mass b=(1-q)^Fintype.card E*(q/(1-q))^presentCoordinates b := by
  classical
  unfold bitField
  dsimp only
  have hq' : 1-q≠0 := by linarith
  have h (e : E) : bernWeight q (b e) =
      (1-q)*(q/(1-q))^(if b e=true then 1 else 0) := by
    cases he:b e
    · simp [bernWeight,he]
    · simp [bernWeight,he]; field_simp
  simp_rw [h]
  rw [prod_mul_distrib,prod_const,card_univ,prod_pow_eq_pow_sum]
  rw [presentCoordinates,card_filter]

/-- Exact reference forest odds, with any fixed exterior, fixed
non-tree graph and forest predicate included together in A. This is an
identity on the literal edge field, not an independence claim after A. -/
theorem reference_conditional_odds_mass (q : ℝ) (hp : 0≤q) (hq : q<1)
    (A : (E→Bool)→Prop) (b : E→Bool) :
    let odds := q/(1-q)
    tiltedMass (bitField q hp hq.le) (vetoWeight A) b =
      (odds^presentCoordinates b*vetoWeight A b)/(∑ x,odds^presentCoordinates x*vetoWeight A x) := by
  classical
  dsimp only
  unfold tiltedMass mean
  simp_rw [reference_bitField_odds_factor q hp hq]
  simp_rw [mul_assoc]
  rw [←mul_sum]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (by linarith : 1-q≠0))

end
end JSP960.CriticalQuery.Reference
