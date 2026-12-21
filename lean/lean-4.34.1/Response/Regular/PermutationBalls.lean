module

public import Response.Regular.BallCount
public import Response.Regular.NearDistance
@[expose] public section

open Finset Real Response.ER Response.ER.Warning
noncomputable section
namespace Response.Regular
variable {V C S : Type} [Fintype V] [Fintype C] [DecidableEq C] [DecidableEq V] [Fintype S]

theorem permutation_balls (G : Net S V) {bad : Finset S} {g r : ℕ}
    (hg : 0 < g) (hs : G.locallySparse bad g)
    (u : Finset (S → Option C)) (H : (S → Option C) → V → Option C)
    (valid : ∀ m ∈ u, G.Valid m (H m)) (h : V → Option C)
    (close : ∀ m ∈ u, ∃ σ : Equiv.Perm C, (errors (fun v => (h v).map σ) (H m)).card ≤ r)
    {t : ℝ} (ht : 0 < t) (hl : t ≤ 1) :
    (u.card:ℝ)*t^r ≤ Fintype.card (Equiv.Perm C) *
      ((t*(Fintype.card C+1:ℝ)+1)^Fintype.card V * 2^(bad.card+Fintype.card S/g)) := by
  let A := fun σ : Equiv.Perm C => u.filter fun m =>
    (errors (fun v => (h v).map σ) (H m)).card ≤ r
  have size : u.card ≤ ∑ σ, (A σ).card := by
    simp only [A,card_filter]
    rw [sum_comm]
    have e : u.card = ∑ _ ∈ u, (1:ℕ) := by simp
    rw [e]
    refine sum_le_sum fun m hm => ?_
    obtain ⟨σ,w⟩ := close m hm
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ σ))
    simp only [w,↓reduceIte,le_refl]
  have e := mul_le_mul_of_nonneg_right (show (u.card:ℝ) ≤ ↑(∑ σ, (A σ).card) by exact_mod_cast size)
    (pow_nonneg ht.le r)
  rw [Nat.cast_sum,Finset.sum_mul] at e
  refine e.trans ?_
  rw [← card_univ (α:=Equiv.Perm C),← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun σ _ => ball_count G hg hs (A σ) H
    (fun m hm => valid m (mem_filter.mp hm).1) (fun v => (h v).map σ)
    (fun _ hm => (mem_filter.mp hm).2) ht hl

end Response.Regular
