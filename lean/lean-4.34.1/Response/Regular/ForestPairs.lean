module

public import Response.ER.Fibre
@[expose] public section

open Finset Response.ER Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular

variable {S V C T L : Type} [Fintype S] [Fintype V] [Fintype C] [Fintype T]
  (G : Net S V) (f : T → V → C → ℝ) (δ : ℝ)

theorem forest_pairs {bad : Finset S} {k b : ℕ} (hk : 0 < k) (hb : 0 < b)
    (hs : G.locallySparse bad k) (hr : ∀ i, G.rev i ≠ i)
    (u : Finset (S → Option C)) (s : Finset ((S → Option C) × (S → Option C)))
    (w : Finset ((V → C) × (V → C))) (g : (S → Option C) → V → L)
    (hu : ∀ m ∈ u, G.Eligible (T := T) δ (g m) 0 b m)
    (ha : ∀ p ∈ s, p.1 ∈ u ∧ p.2 ∈ u)
    (hw : ∀ p ∈ s, ∀ a ∈ G.colours f δ p.1, ∀ d ∈ G.colours f δ p.2, (a,d) ∈ w)
    (hf : ∀ t v c, f t v c ∈ Set.Icc (0:ℝ) 1) (hd : 0 < δ) :
    s.card * (2^(b-1))^2 ≤ w.card * (2^(bad.card + Fintype.card S / k))^2 := by
  refine Balance.pair_count s w u (G.colours f δ) ha ?_ hw ?_
  · intro m hm
    obtain ⟨h,B,hh,hB,h₁,h₂⟩ := (hu m hm).valid
    have he := (Nat.pow_le_pow_right (by decide : 0 < 2) hB).trans
      (Net.plentiful hh hr B h₁ h₂ (hu m hm).stable f hf hd (hu m hm).small)
    rw [show b = b-1+1 by omega,pow_succ] at he
    unfold Net.colours
    rw [card_image_of_injective _ Subtype.val_injective]
    omega
  · intro a
    let J := u.filter fun m => a ∈ G.colours f δ m
    refine le_trans ?_ (G.fixed_extension hk hs J a ?_ ?_ ∅ ?_)
    · apply card_le_card
      intro m hm
      simpa only [J,mem_filter] using hm
    · intro m hm
      obtain ⟨h,_,hh,_⟩ := (hu m (mem_filter.mp hm).1).valid
      exact ⟨h,hh⟩
    · intro m hm
      obtain ⟨a',_,rfl⟩ := mem_image.mp (mem_filter.mp hm).2
      exact a'.property.1
    · intro m hm
      exact card_eq_zero.mp (Nat.eq_zero_of_le_zero (hu m (mem_filter.mp hm).1).few)

theorem forest_proper {m : S → Option C} {b : ℕ} {g : V → L}
    (hu : G.Eligible (T := T) δ g 0 b m)
    {a : V → C} (ha : a ∈ G.colours f δ m) (i : S) :
    a (G.src i) ≠ a (G.dst i) := by
  obtain ⟨a',_,rfl⟩ := mem_image.mp ha
  intro h
  have e := (G.mem_exceptional m _).mpr (a'.property.2 i h).1
  exact (Nat.not_le_of_gt (card_pos.mpr ⟨_,e⟩)) hu.few

end Response.Regular
