module

public import Response.Regular.ForestCover
@[expose] public section

open Finset Real Filter Topology Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular

def middleFamily (V : Type) [Fintype V] (k n : ℕ) (δ : ℝ) :=
  univ.filter fun a : V → Fin k × Fin k =>
    AlmostUnit (measuredOverlap k a) n ∧ MiddleCase δ (measuredOverlap k a)

theorem forest_shuffle {V I : Type} [Fintype I] [Fintype V] [DecidableEq I]
    {k : ℕ} (hk : 0 < k) (v : I × Bool → V)
    (s : Equiv.Perm (I × Bool) → Finset (Messages I k × Messages I k))
    (w : Finset (V → Fin k × Fin k)) (cover : ∀ σ : Equiv.Perm (I × Bool), ForestCover (v ∘ σ) (s σ) w) :
    (∑ σ, ((s σ).card:ℝ))/Fintype.card (Equiv.Perm (I × Bool)) ≤
      exp (-(Fintype.card V*(0.64/k))) * pairCount v w 0 := by
  unfold pairCount Profile.shuffled
  rw [← mul_div_assoc,Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ =>
    forest_cover_bound hk _ _ _ (cover σ)) (by positivity)

theorem forest_middle {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 0.001)
    (ht : 100*exp 2*δ ≤ 0.05) :
    ∀ᶠ k : ℕ in atTop, ∀ d, MiddleBand k d →
      ∃ n : ℕ, ∀ᶠ N : ℕ in atTop,
        ∀ {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
        (v : I × Bool → V)
        (s : Equiv.Perm (I × Bool) → Finset (Messages I k × Messages I k)),
        Fintype.card V = N → (∀ x, histogram v x = d) →
        (∀ σ : Equiv.Perm (I × Bool), ForestCover (v ∘ σ) (s σ) (middleFamily V k n δ)) →
        (∑ σ, ((s σ).card:ℝ))/Fintype.card (Equiv.Perm (I × Bool)) ≤
          exp (-(N*(0.02/k))) := by
  filter_upwards [ordinary_middle hδ hu ht,eventually_gt_atTop (0:ℕ)] with k result hk
  intro d win
  obtain ⟨n,good⟩ := result d win
  refine ⟨n,?_⟩
  filter_upwards [good] with N bound
  intro V I _ _ _ _ v s card reg cover
  have u := forest_shuffle hk v s _ cover
  have w := bound v (middleFamily V k n δ) card reg (fun _ h => (mem_filter.mp h).2)
  rw [card] at u
  exact u.trans ((mul_le_mul_of_nonneg_left w (exp_pos _).le).trans_eq
    (by rw [← exp_add]; congr 1; ring))

end Response.Regular
