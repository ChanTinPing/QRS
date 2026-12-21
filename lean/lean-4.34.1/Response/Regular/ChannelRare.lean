module

public import Response.Regular.ChannelRates
@[expose] public section

open Finset Matrix Response.Regular.Slot.Read
noncomputable section
namespace Response.Regular.Channel
variable {C : Type} [Fintype C] [DecidableEq C] {n d : ℕ} {p : ℝ}

theorem rare_bound (g : FixedInput C (n+1) p) :
    let k := (Fintype.card C:ℝ)
    let D := rare p (Fintype.card C) n
    0 ≤ D ∧ k*(k-1)*(1/2-p)*D ≤ 1-k*p := by
  intro k D
  have t := missing_pair_bound (plantedLetter C p) (fun i => (g.letter i).le)
    (letter_unit p) (hardSet C) (hard_equal p) n
  rw [hard_card] at t
  have e := (recurrences g.many p n).2
  rw [← g.equation] at e
  have many := g.many
  obtain ⟨i,j,ne⟩ := Fintype.exists_pair_of_one_lt_card many
  have z : 0 ≤ twoMissing p (Fintype.card C) n := by
    rw [← specified p n i j ne]
    exact sum_nonneg fun x _ => by
      split
      · exact prod_nonneg fun i _ => (g.letter _).le
      exact le_rfl
  have c : ((Fintype.card C).choose 2:ℝ) = k*(k-1)/2 := by
    rw [Nat.choose_two_right]
    unfold k
    rw [Nat.cast_div (Nat.even_mul_pred_self _ |>.two_dvd) (by norm_num),
      Nat.cast_mul,Nat.cast_sub (by omega)]
    norm_num
  rw [c] at t
  unfold D rare
  refine ⟨div_nonneg z g.norm.le,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ g.norm]
  unfold k at *
  linarith only [e,t]

end Response.Regular.Channel
