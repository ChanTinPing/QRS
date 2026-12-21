module

public import Response.Regular.Pruned
@[expose] public section

open Finset Real Filter Topology Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular

def permAvg {I : Type} [Fintype I] [DecidableEq I] (f : Equiv.Perm I → ℝ) :=
  (∑ σ, f σ)/Fintype.card (Equiv.Perm I)

theorem pruned_second {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 0.001)
    (ht : 100*exp 2*δ ≤ 0.05) :
    ∀ᶠ k : ℕ in atTop, ∀ d, MiddleBand k d →
      ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (ρ : ℝ), 0 < ρ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
        (v : I × Bool → V) (u : Equiv.Perm (I × Bool) → Finset (Messages I k))
        (H : Equiv.Perm (I × Bool) → CentresMap I V k),
        Fintype.card V = N → (∀ x, histogram v x = d) →
        (∀ σ : Equiv.Perm (I × Bool), Pruned (v ∘ σ) (u σ) (H σ) n δ ρ) →
        permAvg (fun σ => ((u σ).card:ℝ)^2) ≤
          permAvg (fun σ => ((lowPairs (u σ) (H σ) δ).card:ℝ)) +
          permAvg (fun σ => ((u σ).card:ℝ)) * exp (ε*N) + exp (-(N*(0.02/k))) := by
  filter_upwards [warning_middle hδ hu ht] with k result
  intro d win ε he
  obtain ⟨n,g⟩ := result d win
  obtain ⟨ρ,hp,z⟩ := pruned_near k he hu
  refine ⟨n,ρ,hp,?_⟩
  filter_upwards [g,z] with N middle near
  intro V I _ _ _ _ v u H card reg cut
  let t := fun σ => middlePairs (u σ) (H σ) δ
  have m := middle v t card reg (fun σ => pruned_middle (cut σ))
  have b (σ) := (split_pairs (u σ) (H σ) δ).trans
    (add_le_add (add_le_add le_rfl (near (v ∘ σ) (u σ) (H σ) n card (cut σ))) le_rfl)
  refine le_trans ?_ (add_le_add le_rfl m)
  have w := Finset.sum_le_sum (s:=univ) (fun σ _ => b σ)
  unfold permAvg
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul] at w
  rw [div_mul_eq_mul_div,← add_div,← add_div]
  exact div_le_div_of_nonneg_right w (by positivity)

end Response.Regular
