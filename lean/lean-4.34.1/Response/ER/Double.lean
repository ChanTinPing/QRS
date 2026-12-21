module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
@[expose] public section
open Finset
open scoped Classical
namespace Response.ER.Balance

variable {A C : Type}

theorem double_count (s : Finset A) (t : Finset C) (F : A → Finset C)
    {l b : ℕ} (hs : ∀ a ∈ s, l ≤ (F a).card)
    (ht : ∀ a ∈ s, F a ⊆ t)
    (hf : ∀ c ∈ t, (s.filter (fun a => c ∈ F a)).card ≤ b) :
    s.card * l ≤ t.card * b := by
  have hx : ∑ a ∈ s, (F a).card = ∑ c ∈ t, (s.filter (fun a => c ∈ F a)).card := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro a ha
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,filter_mem_eq_inter,
      inter_eq_right.mpr (ht _ ha)]
  calc
    _ = ∑ _ ∈ s, l := by simp
    _ ≤ _ := (sum_le_sum hs).trans (hx.le.trans
        ((sum_le_sum hf).trans_eq (by simp)))

theorem pair_count (s : Finset (A × A)) (t : Finset (C × C))
    (u : Finset A) (F : A → Finset C)
    {l b : ℕ} (hs : ∀ p ∈ s, p.1 ∈ u ∧ p.2 ∈ u)
    (hl : ∀ a ∈ u, l ≤ (F a).card)
    (ht : ∀ p ∈ s, ∀ c ∈ F p.1, ∀ d ∈ F p.2, (c,d) ∈ t)
    (hf : ∀ c, (u.filter (fun a => c ∈ F a)).card ≤ b) :
    s.card * l^2 ≤ t.card * b^2 := by
  apply double_count s t (fun p => (F p.1) ×ˢ (F p.2))
  · intro p hp
    rw [card_product,sq]
    exact Nat.mul_le_mul (hl _ (hs p hp).1) (hl _ (hs p hp).2)
  · intro p hp q hq
    exact ht p hp _ (mem_product.mp hq).1 _ (mem_product.mp hq).2
  intro q _
  rw [sq]
  have hh := Nat.mul_le_mul (hf q.1) (hf q.2)
  rw [← card_product] at hh
  apply le_trans _ hh
  apply card_le_card
  intro p hp
  simp only [mem_filter,mem_product] at hp
  obtain ⟨hu,hm⟩ := hp
  exact mem_product.mpr ⟨mem_filter.mpr ⟨(hs p hu).1,hm.1⟩,
    mem_filter.mpr ⟨(hs p hu).2,hm.2⟩⟩
end Response.ER.Balance
