module

public import Response.Regular.SlotNet
public import Response.Regular.BitSaving
@[expose] public section

open Finset Real Response.ER Response.ER.Warning Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular

variable {V I : Type} [Fintype I] [Fintype V] {k : ℕ}

abbrev Messages (I : Type) (k : ℕ) := I × Bool → Option (Fin k)

def ForestCover (v : I × Bool → V) (s : Finset (Messages I k × Messages I k))
    (w : Finset (V → Fin k × Fin k)) : Prop :=
  let G := slotNet v
  s = ∅ ∨ ∃ (bad : Finset (I × Bool)) (r b : ℕ) (u : Finset (Messages I k))
    (T L : Type) (_t : Fintype T) (f : T → V → Fin k → ℝ) (δ : ℝ) (g : Messages I k → V → L),
    0 < r ∧ 0 < b ∧ G.locallySparse bad r ∧
    ((bad.card + Fintype.card (I × Bool) / r:ℕ):ℝ) + 0.475*Fintype.card V/k ≤ ((b-1:ℕ):ℝ) ∧
    (∀ m ∈ u, G.Eligible (T := T) δ (g m) 0 b m) ∧
    (∀ p ∈ s, p.1 ∈ u ∧ p.2 ∈ u) ∧
    (∀ p ∈ s, ∀ a ∈ G.colours f δ p.1, ∀ d ∈ G.colours f δ p.2, jointMap a d ∈ w) ∧
    (∀ t v c, f t v c ∈ Set.Icc (0:ℝ) 1) ∧ 0 < δ

set_option maxHeartbeats 400000 in
theorem forest_cover_bound (hk : 0 < k) (v : I × Bool → V)
    (s : Finset (Messages I k × Messages I k))
    (w : Finset (V → Fin k × Fin k)) (cover : ForestCover v s w) :
    (s.card:ℝ) ≤ exp (-(Fintype.card V*(0.64/k))) * ∑ a ∈ w, budget clash 0 (a ∘ v) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (proper_pair_bound v w) (exp_pos _).le)
  rcases cover with h|⟨bad,r,b,u,T,L,t,f,δ,g,hr,hb,hs,gap,hu,ha,hw,hf,hd⟩
  · rw [h,card_empty,Nat.cast_zero]; positivity
  refine bit_saving (Nat.cast_nonneg _) hk ?_ gap
  refine forest_pairs (slotNet v) f δ hr hb hs (slot_ne v) u s (properPairs v w) g hu ha ?_ hf hd
  intro p hp a x d y
  exact proper_pair_mem v w a d (hw p hp a x d y)
    (forest_proper _ f δ (hu _ (ha p hp).1) x) (forest_proper _ f δ (hu _ (ha p hp).2) y)

end Response.Regular
