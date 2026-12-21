module

public import Response.Regular.TapeMean
public import Response.Regular.ExpansionCost
@[expose] public section

open Finset Real Equiv Filter Topology
open scoped Classical
noncomputable section
namespace Response.Regular

theorem expansion_loss (C : ℝ) {δ : ℝ} (hδ : δ ≤ 1/1000000) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      ∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
        (φ : E × Bool ≃ V × Fin (n+1)) (A : Finset (StarTape V (Fin k) (n+1))) (r : ℕ),
        Fintype.card V = N → ρ*N ≤ r →
        (∀ x ∈ A, viable x ∧ upperPorts φ p η x ∧
          largeClasses (exposurePrice k (n+1) N) x) →
        q p k^Fintype.card E *
          testedMean φ A (fun σ m h => ¬ NoLargeChanges (groupedNet φ σ) m h k δ r) ≤
          Z p k (n+1)^N * exp (N*(-ρ/8)) := by
  filter_upwards [planted_expansion C hδ,uniform_scale_data C,eventually_ge_atTop 6]
    with k g sd hk
  intro n p win i ρ hp
  have z := (support_parameters (by exact_mod_cast hk) i (sd n p win i)).2.2
  let η := (ρ/2) / ((n+1:ℕ):ℝ)
  refine ⟨η,by unfold η; positivity,?_⟩
  filter_upwards [expansion_cost k (n+1) hp,eventually_ge_atTop 1] with N pay hn
  intro E V _ _ _ _ φ A r size rad typ
  subst N
  have hη : ((n+1:ℕ):ℝ)*η ≤ ρ/2 := le_of_eq (mul_div_cancel₀ _ (by positivity))
  have paid := (g n p win i φ A η hn typ r).trans (pay φ rfl hη rad)
  let P := fun σ (m : V × Fin (n+1) → Option (Fin k)) h =>
    ¬ NoLargeChanges (groupedNet φ σ) m h k δ r
  have e := tape_mean φ A (fun x hx => (typ x hx).1) P p
  rw [Fintype.card_fin] at e
  have est := (div_le_iff₀ (pow_pos z _)).mp (e.symm.trans_le paid)
  exact est.trans_eq (mul_comm _ _)

end Response.Regular
