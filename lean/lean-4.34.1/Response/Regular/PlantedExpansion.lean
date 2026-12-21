module

public import Response.Regular.PlantedTypical
public import Response.Regular.UniformExpansion
@[expose] public section

open Finset Real Equiv Filter Topology Response.ER
open scoped Classical
noncomputable section
namespace Response.Regular

theorem support_parameters {k n : ℕ} {p : ℝ} (hk : 6 ≤ (k:ℝ))
    (i : p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)))
    (data : ScaleData (Fin k) n p) :
    (∀ c, 0 < plantedLetter (Fin k) p c) ∧ 0 < q p k ∧ 0 < Z p k (n+1) := by
  have kp : 0 < (k:ℝ) := by linarith only [hk]
  have km : 0 < (k:ℝ)-1 := by linarith only [hk]
  obtain ⟨hp,u,t,hz,_⟩ := support_inputs hk i data
  obtain ⟨lo,hi⟩ := i
  unfold endpoint at lo hi
  rw [div_le_iff₀ kp] at lo
  rw [le_div_iff₀ kp] at hi
  have l : 3/5/((k:ℝ)-1) < 1 := by field_simp; linarith
  have small : 0 < 1-k*p := by
    linarith only [hi,show 0 < 2/5/((k:ℝ)-1) by positivity]
  have pos : 0 < p := pos_of_mul_pos_right (show 0 < k*p by linarith only [l,lo]) kp.le
  refine ⟨?_,?_,hz⟩
  · intro c
    cases c
    · simpa [plantedLetter] using small
    · exact pos
  · unfold q
    linarith only [t,mul_nonneg u hp]

theorem planted_expansion (C : ℝ) {δ : ℝ} (hδ : δ ≤ 1/1000000) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      ∀ {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
        (φ : E × Bool ≃ V × Fin (n+1)) (A : Finset (StarTape V (Fin k) (n+1))) (η : ℝ),
        0 < Fintype.card V →
        (∀ x ∈ A, viable x ∧ upperPorts φ p η x ∧
          largeClasses (exposurePrice k (n+1) (Fintype.card V)) x) →
        ∀ r : ℕ, eventWeight (outcomes φ A) (fun _ => plantingMass E V (Fin k) (n+1) p)
          (fun ω => ¬ NoLargeChanges (tapeNet φ ω) (tapeOut ω) (tapeCentre ω) k δ r) ≤
          tapeError E (Option (Fin k)) η * ((1/2:ℝ)^r * 2) := by
  filter_upwards [uniform_expansion C hδ,uniform_scale_data C,eventually_ge_atTop 6]
    with k g sd hk
  intro n p win i E V _ _ _ _ φ A η hn typ r
  obtain ⟨hl,hq,hz⟩ := support_parameters (by exact_mod_cast hk) i (sd n p win i)
  have q' : 0 < q p (Fintype.card (Fin k)) := by simpa only [Fintype.card_fin] using hq
  have z' : 0 < Z p (Fintype.card (Fin k)) (n+1) := by simpa only [Fintype.card_fin] using hz
  have t := planted_typical φ A hl q' z' typ
  refine g n p win i _ _ _ _ _ tapeCentre _ hn (by unfold tapeError; positivity)
    (fun _ _ => by unfold plantingMass; positivity) (fun _ _ _ => rfl) ?_ t r
  intro ω hω
  obtain ⟨m,e⟩ := (mem_filter.mp hω).2
  exact paired_valid φ ω.1 ω.2 (typ _ m).1 e

end Response.Regular
