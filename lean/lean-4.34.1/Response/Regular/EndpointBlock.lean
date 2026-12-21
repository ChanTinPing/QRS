module

public import Response.Regular.StarSetCost
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {ι A B Γ Δ D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D]
variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {R : PinRule ι A Γ} {S : PinRule ι B Δ}

theorem endpoint_block (V : PinView R) (W : PinView S) (I : Finset A) (J : Finset B)
    (proj : D → A) (σ : D → B) (f : D → Bool → Bool → ℝ)
    {M : ℝ} (hm : 1 ≤ M)
    (cap : (Fintype.card ι:ℝ)*activeSite proj σ I J f ≤ ((I.card+J.card:ℕ):ℝ)*M) :
    let r := I.card+J.card
    let U := retainedSite proj σ I J f
    (2:ℝ)^r * (∑ x ∈ selectionBlock V W I J,
      |∏ i, siteSum R S proj σ (fun _ => f) x.1 x.2 i|) ≤
      (2*M*exp 1)^r * exp (-(Fintype.card ι:ℝ)*(1-U)) := by
  intro r U
  have p : 0 < M := by linarith
  have n := charge_nonneg proj σ I J f hm
  let b := activeSite proj σ I J f/M - (1-U)
  have q : chargedSite proj σ I J f M ≤ exp b := by
    refine (unmarked_charge proj σ I J f hm).trans (le_trans ?_ (add_one_le_exp b))
    unfold b U activeSite retainedSite
    exact le_of_eq (by ring)
  have u : (Fintype.card ι:ℝ)*b ≤ (r:ℝ) + -(Fintype.card ι:ℝ)*(1-U) := by
    unfold b
    rw [mul_sub,← mul_div_assoc]
    have h := (div_le_iff₀ p).mpr cap
    unfold r
    linarith only [h]
  have e := discounted_site_sum V W I J proj σ (fun _ => f) hm
  simp only [Finset.prod_const,Finset.card_univ] at e
  simp only [Finset.abs_prod]
  refine (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (2:ℝ)^r)).trans ?_
  have l := (pow_le_pow_left₀ n q (Fintype.card ι)).trans (by
    rw [← exp_natCast_mul]
    exact exp_le_exp.mpr u : _ ≤ exp ((r:ℝ)+ -(Fintype.card ι:ℝ)*(1-U)))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l
    (pow_nonneg p.le r)) (by positivity : 0 ≤ (2:ℝ)^r)).trans_eq ?_
  rw [exp_add,mul_pow (2*M) (exp 1),mul_pow (2:ℝ) M,← exp_natCast_mul,mul_one]
  ring

end Response.Regular
