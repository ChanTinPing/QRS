module

public import Response.Regular.IncidenceTransfer
@[expose] public section

open Finset Real Filter Topology Response.ER Response.ER.Profile
noncomputable section
namespace Response.Regular

theorem intermediate_transfer {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 0.001)
    (ht : 100*exp 2*δ ≤ 0.05) :
    ∀ᶠ k : ℕ in atTop, ∀ d, MiddleBand k d →
      ∃ n : ℕ, ∀ᶠ N : ℕ in atTop,
        ∀ {V I X : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
        (v : I × Bool → V) (s : Finset X) (t : Finset (V → Fin k × Fin k))
        (f : (I × Bool → V) → X → ℝ)
        (W : (I × Bool → V) → X → (V → Fin k × Fin k) → ℝ),
        Fintype.card V = N → (∀ x, histogram v x = d) →
        (∀ a ∈ t, AlmostUnit (measuredOverlap k a) n ∧ MiddleCase δ (measuredOverlap k a)) →
        (∀ σ : Equiv.Perm (I × Bool), ∀ i ∈ s,
          exp (N*(0.65/k)) * f (v ∘ σ) i ≤ ∑ j ∈ t, W (v ∘ σ) i j) →
        (∀ σ : Equiv.Perm (I × Bool), ∀ j ∈ t,
          (∑ i ∈ s, W (v ∘ σ) i j) ≤ exp (N*(0.01/k)) * budget clash 0 (j ∘ v ∘ σ)) →
        Profile.shuffled v (fun w => ∑ i ∈ s, f w i) ≤ exp (-(N*(0.02/k))) := by
  filter_upwards [ordinary_middle hδ hu ht] with k result
  intro d win
  obtain ⟨n,good⟩ := result d win
  refine ⟨n,?_⟩
  filter_upwards [good] with N bound
  intro V I X _ _ _ _ v s t f W card reg mid forward reverse
  have u := shuffled_transfer v s t f (fun w j => budget clash 0 (j ∘ w)) W forward reverse
  exact u.trans ((mul_le_mul_of_nonneg_left (bound v t card reg mid) (exp_pos _).le).trans_eq
    (by rw [← exp_add]; congr 1; ring))

end Response.Regular
