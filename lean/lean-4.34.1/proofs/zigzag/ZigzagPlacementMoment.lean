module

public import Response.Zigzag.Slots
@[expose] public section

/-!
# Placement moments for the colour repair

A uniformly permuted residual partition meets a fixed candidate label
in disjoint groups. The placement denominator uses only the number of
points in that label. Summing the nonempty group activities controls
the weighted internal-pair count used in the damage estimate.
-/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots

variable {n b k : ℕ} {V : Block n} {P : Finset (Block n)}

def internalCount (U : Block n) (P : Finset (Block n)) (σ : Equiv.Perm V) : ℕ :=
  (internal (rename σ.symm P) ∩ inside U).card

def groupActivity (V U D : Block n) : ℝ :=
  ∑ S ∈ (supports (inside U) V).erase ∅, activity (inside U) 2 S *
    (D.card.descFactorial S.card : ℝ) * (1 / ((V.card - U.card : ℕ):ℝ))^S.card

def placementActivity (V U : Block n) (P : Finset (Block n)) : ℝ :=
  ∑ D : P, groupActivity V U D.val

private theorem supported_subset {U S : Block n} (hs : S ∈ supports (inside U) V) :
    S ⊆ V ∩ U := by
  have pair := mem_filter.mp hs
  apply subset_inter (mem_powerset.mp pair.1)
  rw [← pair.2]
  have inc : marked (inside U) S ⊆ marked (inside U) U := by
    rw [marked, marked, inter_self]
    exact inter_subset_right
  exact (union_subset_union (image_subset_image inc) (image_subset_image inc)).trans
    (point_subset (inside U) U)

theorem placementActivity_nonneg (V U : Block n) (P : Finset (Block n)) :
    0 ≤ placementActivity V U P := by
  apply sum_nonneg
  intro D _
  apply sum_nonneg
  intro S _
  exact mul_nonneg (mul_nonneg (activity_nn (by norm_num) _) (by positivity)) (by positivity)

private theorem factorial_payment {U : Block n} (hUV : U.card < V.card)
    (hp : P ∈ parts V b k) (S : P → Block n) (hs : ∀ i, S i ∈ supports (inside U) V)
    (σ : Equiv.Perm V) (fit : fits S Subtype.val σ) :
    ((V.card - (univ.biUnion S).card).factorial : ℝ) ≤
      V.card.factorial * ∏ i, (1 / ((V.card - U.card : ℕ):ℝ))^(S i).card := by
  let z := (univ.biUnion S).card
  have hU : univ.biUnion S ⊆ U := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (supported_subset (hs i)).trans inter_subset_right hi
  have hz : z ≤ U.card := card_le_card hU
  have pair : (↑(univ : Finset P) : Set P).PairwiseDisjoint S := by
    intro i _ j _ hne
    exact disjoint_left.mpr fun x hx hy => disjoint_left.mp
      ((mem_filter.mp hp).2.2.2 i.val i.property j.val j.property
        (fun eq => hne (Subtype.ext eq))) (fit i x hx) (fit j x hy)
  have count : z = ∑ i, (S i).card := card_biUnion pair
  have price : (V.card-U.card)^z ≤ V.card.descFactorial z :=
    (Nat.pow_le_pow_left (by omega : V.card-U.card ≤ V.card+1-z) z).trans (Nat.pow_sub_le_descFactorial _ _)
  have pos : (0:ℝ) < (V.card-U.card:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hUV
  change ((V.card-z).factorial:ℝ) ≤ _
  rw [prod_pow_eq_pow_sum, ← count, one_div_pow, mul_one_div]
  refine (le_div_iff₀ (pow_pos pos _)).mpr ?_
  have h : ((V.card-z).factorial:ℝ) * ((V.card-U.card:ℕ):ℝ)^z ≤
      (V.card-z).factorial * (V.card.descFactorial z:ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast price) (by positivity)
  exact h.trans_eq (by exact_mod_cast Nat.factorial_mul_descFactorial (hz.trans hUV.le))

theorem placement_exponential (U : Block n) (hUV : U.card < V.card)
    (hp : P ∈ parts V b k) :
    (∑ σ : Equiv.Perm V, (2:ℝ)^internalCount U P σ) ≤
      V.card.factorial * exp (placementActivity V U P) := by
  let E := supports (inside U) V
  let w := activity (inside U) 2
  let r (S : Block n) := (1 / ((V.card - U.card : ℕ):ℝ))^S.card
  have ha := average (A:=Unit) E (fun D : P => D.val) (fun _ => w)
    (fun _ => 1) (fun _ => r)
    (fun S h => (supported_subset h).trans inter_subset_left)
    (fun _ S => activity_nn (by norm_num) S) (fun _ => zero_le_one)
    (fun _ _ => by unfold r; positivity)
    (fun S hs σ fit => by
      simpa only [Fintype.sum_unique, one_mul] using factorial_payment hUV hp S hs σ fit)
  simp only [Fintype.sum_unique, one_mul] at ha
  refine (sum_le_sum (s:=univ) (fun σ _ => ?_)).trans
    (ha.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · have h := multi (inside U) σ hp (by norm_num : (1:ℝ) ≤ 2)
    simpa only [internalCount, w, E, bound, one_mul] using h
  have h0 : (∅ : Block n) ∈ E := mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _), by simp [points, marked, inside]⟩
  have fact (D : P) : factor E D.val.card w r = 1 + groupActivity V U D.val := by
    unfold factor groupActivity
    change (∑ S ∈ E, w S * (D.val.card.descFactorial S.card:ℝ) * r S) =
      1 + ∑ S ∈ E.erase ∅, w S * (D.val.card.descFactorial S.card:ℝ) * r S
    rw [← sum_erase_add _ _ h0]
    simp [w, activity, r, add_comm]
  rw [placementActivity, Real.exp_sum]
  refine prod_le_prod₀ (fun D _ => ?_) (fun D _ => ?_)
  · exact sum_nonneg fun S _ =>
      mul_nonneg (mul_nonneg (activity_nn (by norm_num) _) (by positivity)) (by unfold r; positivity)
  · rw [fact]
    rw [add_comm]
    exact add_one_le_exp _

/-- This is the placement factor (E[R 2^R]) in the damage bound.
The activity sum is kept explicit for the asymptotic endpoint estimates. -/
theorem placement_moment (U : Block n) (hUV : U.card < V.card) (hp : P ∈ parts V b k)
    (small : placementActivity V U P ≤ 1/2) :
    (∑ σ : Equiv.Perm V, (internalCount U P σ:ℝ) * (2:ℝ)^internalCount U P σ) /
      V.card.factorial ≤ 4 * (U.card.choose 2:ℝ) * placementActivity V U P := by
  let C := (U.card.choose 2:ℝ)
  let W := placementActivity V U P
  let F : ℝ := V.card.factorial
  have hF : 0 < F := by unfold F; positivity
  have nn : 0 ≤ W := placementActivity_nonneg _ _ _
  have hW : W ≤ 1/2 := small
  have gate : exp W ≤ 1 + 2*W := by
    apply le_of_mul_le_mul_left _ (show 0 < 1-W by linarith)
    have h := add_one_le_exp (-W)
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at h
    nlinarith [mul_nonneg (show 0 ≤ 1-2*W by linarith) nn]
  have per (σ : Equiv.Perm V) : (internalCount U P σ:ℝ) * 2^internalCount U P σ ≤
      (2*C) * ((2:ℝ)^internalCount U P σ-1) := by
    let R := internalCount U P σ
    change (R:ℝ) * 2^R ≤ (2*C)*((2:ℝ)^R-1)
    by_cases hz : R = 0
    · simp [hz]
    have hC : (R:ℝ) ≤ C := by
      have h := card_le_card (inter_subset_right :
        internal (rename σ.symm P) ∩ inside U ⊆ inside U)
      rw [inside_size] at h
      exact Nat.cast_le.mpr h
    have h2 : (2:ℝ) ≤ (2:ℝ)^R := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.pos_of_ne_zero hz)
    have t := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (2:ℝ)^R)
    nlinarith [mul_nonneg (by positivity : 0 ≤ C) (sub_nonneg.mpr h2)]
  have total := sum_le_sum (s:=univ) (fun σ _ => per σ)
  have e : (∑ σ : Equiv.Perm V, (2:ℝ)^internalCount U P σ) ≤ F * exp W :=
    placement_exponential U hUV hp
  have card : (Fintype.card (Equiv.Perm V):ℝ) = F := by
    rw [Fintype.card_perm, Fintype.card_coe]
  rw [← mul_sum, sum_sub_distrib] at total
  simp only [sum_const, nsmul_eq_mul, card_univ, mul_one, card] at total
  apply (div_le_iff₀ hF).mpr
  refine total.trans ((mul_le_mul_of_nonneg_left (sub_le_sub_right e F) (by positivity)).trans ?_)
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left gate hF.le) (by positivity : 0 ≤ 2*C)
  nlinarith only [h]

end Response.Zigzag.Replica.FibreRepair
