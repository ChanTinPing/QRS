module

public import ZigzagExclTilt
@[expose] public section

/-! The Laplace estimate for a specified residual partition.
Each distinct class at the residual cap is charged exactly once. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica.Laplace
open Residue
variable {n a b : ℕ} {Y : Finset (Label n a)} {J : Finset (Label n b)}
  {s t : Label n b} {G : Graph n} {E : ER.Edges n} {r : ℝ}

variable {k : ℕ} {V : Block n} {P : Finset (Block n)} {e R : ℝ}

def partitionSum (Y : Finset (Label n a)) (e : ℝ) (b : ℕ) (P : Finset (Block n)) :=
  ∑ G ∈ fibre Y, if Disjoint G.val (internal P) then exp (-e*(count b G:ℝ)) else 0

theorem marked_prod (P : Finset (Block n)) (e : ℝ) (b : ℕ) :
    ∏ D ∈ P, marked b e D = exp (-e*((chosen b P).card:ℝ)) * ∏ D ∈ P, fair D := by
  simp only [marked,marker,prod_mul_distrib]
  rw [← prod_filter,prod_const,chosen_count,mul_comm (-e),exp_natCast_mul,mul_comm]

theorem partition_bound (Y : Finset (Label n (b+1))) (hp : P ∈ parts V (b+1) k)
    (he : 0 ≤ e) (hb : 2 ≤ b)
    (hR : ∑ s ∈ neutral Y (internal P) b, debit Y e s ≤ R) :
    partitionSum Y e b P ≤
      (fibre Y).card * exp R * (price Y P * ∏ D ∈ P, marked b e D) := by
  have hu (t) (ht : t ∈ chosen b P) : inside t.val ⊆ internal P :=
    fun _ h => mem_biUnion.mpr ⟨t.val,(mem_filter.mp ht).2,h⟩
  refine le_trans (forced Y (Hazard.internal_pairs P) he (chosen b P) hb hu) ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hR)
      (by positivity)) (by positivity)) (exp_pos _).le) ?_
  rw [marked_prod]
  simp only [fair,price,prod_inv_distrib,prod_pow_eq_pow_sum,← internal_card hp]
  have hc : (internal P).card =
      (internal P \ Zigzag.holes Y).card + (internal P ∩ Zigzag.holes Y).card :=
    (card_sdiff_add_card_inter _ _).symm
  rw [hc,pow_add]
  exact le_of_eq (by field_simp)

theorem holes_bound (Y : Finset (Label n a)) :
    (Zigzag.holes Y).card ≤ Y.card * a^2 := by
  rw [← smul_eq_mul,← sum_const]
  refine card_biUnion_le.trans (sum_le_sum ?_)
  intro t _
  rw [inside_size,(mem_powersetCard.mp t.property).2]
  exact Nat.choose_le_pow _ _

def expense (n b : ℕ) (e w d : ℝ) :=
  e * ((expected n (b+1)+d)*liftCost n b + e*(expected n b * Cover.subtotal n b 2 0) +
    (w+n)*(b+1:ℝ)^2 * Hazard.coef n b)

theorem expense_bound (g : Cover.Good n b) (hμ : expected n (b+1) ≤ expected n b)
    (he : 0 ≤ e) (hb : 2 ≤ b) (hn : b ≤ n) (hk : k ≤ n) (hp : P ∈ parts V (b+1) k)
    {w d : ℝ} {Y : Finset (Label n (b+1))} (hw : Y.card ≤ w) (hd : Hazard.dirt Y ≤ d) :
    ∑ s ∈ neutral Y (internal P) b, debit Y e s ≤
      expense n b e w d - (1-exp (-e))*expected n b := by
  have he' : 0 ≤ 1-exp (-e) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have he'' : 1-exp (-e) ≤ e := by linarith [add_one_le_exp (-e)]
  have hh := (card_union_le (Zigzag.holes Y) (internal P)).trans
    (Nat.add_le_add (holes_bound Y) (Hazard.internal_bound hp hk))
  have hi : ((Zigzag.holes Y ∪ internal P).card:ℝ) ≤ (w+n)*(b+1:ℝ)^2 := by
    refine le_trans (Nat.cast_le.mpr hh) ?_
    push_cast
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hw (by positivity)) le_rfl
  have hc : 0 ≤ Uniform.intensity n b := by unfold Uniform.intensity expected; positivity
  have h₀ : 0 ≤ liftCost n b := by
    have := Cover.prem_nn b
    have := Cover.bill_nn n b 2 0 0
    unfold liftCost
    positivity
  have hw' : 0 ≤ w := le_trans (by positivity) hw
  have hf : 0 ≤ Cover.subtotal n b 2 0 := by
    have := Cover.prem_nn b
    have := Cover.bill_nn n b 2 1 0
    unfold Cover.subtotal
    positivity
  refine le_trans (debit_sum g hμ he Y hb hn (Hazard.internal_pairs P)) ?_
  rw [mul_sub,expense]
  refine sub_le_sub ?_ le_rfl
  have hd₀ : 0 ≤ Hazard.dirt Y := sum_nonneg fun t _ => Hazard.dirty_nn Y t
  refine mul_le_mul he'' ?_ (by unfold toll expected; positivity) he
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl hd) h₀) le_rfl)
    (mul_le_mul hi (Hazard.kappa_upper hn hb) hc (by positivity))
#print axioms expense_bound

#print axioms partition_bound

end Response.Zigzag.Replica.Laplace
end
