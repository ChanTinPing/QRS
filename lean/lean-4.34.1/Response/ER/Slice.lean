module

public import Response.ER.Coins
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
@[expose] public section
open Finset
noncomputable section
namespace Response.ER.Fixed
variable {I : Type} [DecidableEq I] (s : Finset I) {a b : ℕ}

def atSize (f : Finset I → ℝ) (k : ℕ) :=
  (∑ t ∈ powersetCard k s, f t) / s.card.choose k

omit [DecidableEq I] in
theorem multiply (f : Finset I → ℝ) (h : a ≤ s.card) :
    s.card.choose a * atSize s f a = ∑ t ∈ powersetCard a s, f t := by
  exact mul_div_cancel₀ _ (by exact_mod_cast (Nat.choose_pos h).ne' : (s.card.choose a:ℝ) ≠ 0)

theorem monotone {f : Finset I → ℝ} (hf : Antitone f) (hab : a ≤ b) (hb : b ≤ s.card) :
    atSize s f b ≤ atSize s f a := by
  have hn (t : Finset I) (h : t ∈ powersetCard b s) :
      ((powersetCard a s).filter (· ⊆ t)).card = b.choose a := by
    obtain ⟨ht,he⟩ := mem_powersetCard.mp h
    have heq : (powersetCard a s).filter (· ⊆ t) = powersetCard a t := by
      ext u
      simp only [mem_filter,mem_powersetCard]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans ht,h.2⟩,h.1⟩⟩
    rw [heq,card_powersetCard,he]
  have hsum : (b.choose a:ℝ) * (∑ t ∈ powersetCard b s, f t) ≤
      ((s.card-a).choose (b-a):ℝ) * ∑ u ∈ powersetCard a s, f u := by
    calc
      _ = ∑ t ∈ powersetCard b s, ∑ u ∈ powersetCard a s, if u ⊆ t then f t else 0 := by
          rw [mul_sum]
          apply sum_congr rfl
          intro t ht
          rw [← sum_filter,sum_const,hn t ht,nsmul_eq_mul]
      _ ≤ ∑ t ∈ powersetCard b s, ∑ u ∈ powersetCard a s, if u ⊆ t then f u else 0 := by
          apply sum_le_sum
          intro t _
          apply sum_le_sum
          intro u _
          split
          · exact hf (by assumption)
          exact le_rfl
      _ = _ := by
          rw [sum_comm,mul_sum]
          apply sum_congr rfl
          intro u hu
          obtain ⟨hs,he⟩ := mem_powersetCard.mp hu
          rw [← sum_filter,sum_const,card_filter_powersetCard_subset u s b hs (he.trans_le hab),
            he,nsmul_eq_mul]
  rw [← multiply s f hb,← multiply s f (hab.trans hb),← mul_assoc,← mul_assoc] at hsum
  have hh : (b.choose a:ℝ) * s.card.choose b =
      ((s.card-a).choose (b-a):ℝ) * s.card.choose a := by
    exact_mod_cast (by rw [mul_comm, Nat.choose_mul hab,mul_comm] :
      b.choose a * s.card.choose b = (s.card-a).choose (b-a) * s.card.choose a)
  rw [← hh] at hsum
  exact le_of_mul_le_mul_left hsum (by exact_mod_cast Nat.mul_pos (Nat.choose_pos hab) (Nat.choose_pos hb))
theorem mixture (p : ℝ) (f : Finset I → ℝ) :
    coin s p f = coin s p (fun t => atSize s f t.card) := by
  unfold coin
  rw [sum_powerset,sum_powerset]
  apply sum_congr rfl
  intro a ha
  let w : ℝ := p^a * (1-p)^(s.card-a)
  have he (g : Finset I → ℝ) :
      (∑ t ∈ powersetCard a s, ((∏ _ ∈ t,p) * ∏ _ ∈ s \ t, (1-p))*g t) =
      w * ∑ t ∈ powersetCard a s, g t := by
    rw [mul_sum]
    apply sum_congr rfl
    intro t ht
    obtain ⟨hs,hn⟩ := mem_powersetCard.mp ht
    rw [prod_const,prod_const,card_sdiff_of_subset hs,hn]
  rw [he,he (fun t => atSize s f t.card),sum_powersetCard a s (atSize s f),nsmul_eq_mul,
    multiply s f (Nat.le_of_lt_succ (mem_range.mp ha))]

theorem bounds {f : Finset I → ℝ} (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    atSize s f k ∈ Set.Icc (0:ℝ) 1 := by
  unfold atSize
  refine ⟨div_nonneg (sum_nonneg fun t _ => (hf t).1) (by positivity),?_⟩
  by_cases h : k ≤ s.card
  · rw [div_le_iff₀ (by exact_mod_cast Nat.choose_pos h : (0:ℝ)<s.card.choose k)]
    exact (sum_le_sum (s := powersetCard k s) fun t _ => (hf t).2).trans_eq (by simp)
  simp [Nat.choose_eq_zero_of_lt (not_le.mp h)]
end Response.ER.Fixed
