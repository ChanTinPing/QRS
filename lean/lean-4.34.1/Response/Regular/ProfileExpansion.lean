module

public import Response.Regular.ProfileFirst
public import Response.Regular.ProfileFloor
public import Response.Regular.ExpansionLoss
@[expose] public section

open Finset Real Filter Topology
open scoped Classical
noncomputable section
namespace Response.Regular

theorem profile_expansion (C : ℝ) {δ : ℝ} (hδ : δ ≤ 1/1000000) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      ∀ g : FixedInput (Fin k) n p, ∀ ρ : ℝ, 0 < ρ →
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
        (φ : E × Bool ≃ V × Fin (n+1)) (r : ℕ),
        Fintype.card V = N → ρ*N ≤ r →
        Nonempty (StarProfile V E g η) ∧
        ∀ P : StarProfile V E g η,
          Z p k (n+1)^N * exp (N*(-ε)) ≤ q p k^Fintype.card E *
            testedMean φ (typeSet V P.t) (fun _ _ _ => True) ∧
          testedMean φ (typeSet V P.t)
            (fun σ m h => ¬ NoLargeChanges (groupedNet φ σ) m h k δ r) ≤
          exp (N*(-ρ/16)) * testedMean φ (typeSet V P.t) (fun _ _ _ => True) := by
  filter_upwards [expansion_loss C hδ,eventually_ge_atTop 6] with k g0 hk
  intro n p win i g ρ hp ε he
  obtain ⟨η₀,h₀,bad⟩ := g0 n p win i ρ hp
  let ε' := min ε (ρ/16)
  have he' : 0 < ε' := by unfold ε'; positivity
  let η := min (min η₀ 1) (ε'/2)
  have hη : 0 < η := by unfold η; positivity
  have sm : η ≤ ε'/2 := min_le_right _ _
  have lt : η < ε' := by linarith only [he',sm]
  have low : η ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
  have one : η ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨η,hη,lt.le.trans (min_le_left _ _),?_⟩
  filter_upwards [bad,profile_first g lt,star_profile g hη] with N loss first exist
  intro E V _ _ _ _ φ r size rad
  refine ⟨exist size φ,fun P => ?_⟩
  have lo := first size le_rfl P φ
  rw [Fintype.card_fin] at lo
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg N))) (by
        have z := g.star_pos
        rw [Fintype.card_fin] at z
        positivity)) lo
  have hl : ∀ a, 2/5 ≤ Fintype.card (Fin k) * plantedLetter (Fin k) p a :=
    letter_lower (by rw [Fintype.card_fin]; exact_mod_cast hk)
      (by simpa only [Fintype.card_fin] using i)
  have l := loss φ (typeSet V P.t) r size rad (fun x hx => by
    refine ⟨P.live hx,⟨P.ports,P.port_type φ hx,fun a => ?_⟩,?_⟩
    · exact (P.upper a).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr low)
        (mul_nonneg (g.letter _).le (g.letter _).le))
    · simpa only [Fintype.card_fin,size] using P.large one hl φ hx)
  have q0 := g.qpos
  have z0 := g.star_pos
  rw [Fintype.card_fin] at q0 z0
  apply le_of_mul_le_mul_left _ (pow_pos q0 (Fintype.card E))
  rw [mul_left_comm _ (exp _)]
  refine l.trans (le_trans ?_ (mul_le_mul_of_nonneg_left lo (exp_pos _).le))
  rw [mul_left_comm (exp _) (Z _ _ _ ^ _),← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (pow_nonneg z0.le _)
  have t : ε' ≤ ρ/16 := min_le_right _ _
  linarith only [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) N)]

end Response.Regular
