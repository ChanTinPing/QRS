module

public import RegularSupport
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Factorial.Cast
public import Mathlib.Data.Nat.Factorial.BigOperators
@[expose] public section

/-! The two independent choices in a rooted, directed cycle description. -/
open Filter Real Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit


theorem fresh_eq (L n : ℕ) : (n.descFactorial L : ℝ) = fresh L n := by
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, fresh]
  by_cases h : L ≤ n
  · exact prod_congr rfl fun i hi => Nat.cast_sub ((mem_range.mp hi).le.trans h)
  have hn := mem_range.mpr (lt_of_not_ge h)
  rw [prod_eq_zero hn (by simp), prod_eq_zero hn (by simp)]

theorem avoiding_embeddings {n : ℕ} (L : ℕ) (s : Finset (Fin n)) :
    (Fintype.card (Fin L ↪ ↑(sᶜ : Finset (Fin n))) : ℝ) = fresh L (n-s.card) := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, card_compl,
    Fintype.card_fin, fresh_eq]

theorem socket_choices (d L : ℕ) :
    (Fintype.card (Fin L → Fin 2 ↪ Fin d) : ℝ) = ((d:ℝ)*(d-1))^L := by
  rw [Fintype.card_fun, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_descFactorial_two]

theorem cycle_coefficient (d i : ℕ) :
    ((d:ℝ)*(d-1))^(i+3) / (2*((i:ℝ)+3)) = (d:ℝ)^(i+3) * cycleRate ((d:ℝ)-1) (i+2) := by
  unfold cycleRate
  push_cast
  rw [mul_pow, mul_div_assoc, show (i:ℝ)+2+1 = i+3 by ring]

#print axioms avoiding_embeddings
#print axioms socket_choices
end Response.Regular.PairingLimit
