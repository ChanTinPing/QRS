module

public import RegularCyclicBudget
public import RegularLength
@[expose] public section

/-! The recorded forbidden cycle index is bounded by the residual cycle
count, with a unit allowance for double edges. -/
open Filter Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit

open Marked SelfClass

def cyclicCount {n d k : ℕ} (x : StarTape (Fin n) (Fin k) (d+1))
    (F : socket n (d+1) → socket n (d+1)) : ℕ :=
  (cyclic Prod.fst (Residual.join x) (Residual.wilds x) F).card

theorem banned_index_le {n d k i : ℕ}
    (x : StarTape (Fin n) (Fin k) (d+1)) (τ : socket n (d+1) → socket n (d+1))
    (σ : Config (d+1) n) (turn : Function.Involutive τ) (ok : viable x)
    (pair : agrees x (mate τ σ)) {P : Pattern n (d+1)} (hp : P ∈ rings n (d+1) i)
    (hf : fits τ σ P) (hb : menuRule k (d+1) n P x) :
    i ≤ max 1 (cyclicCount x (mate τ σ)) := by
  obtain rfl | rfl | i := i
  · exact Nat.zero_le _
  · exact le_max_left _ _
  · obtain ⟨z, rfl⟩ := mem_longPins.mp hp
    have bound := long_cyclic_budget z x τ σ turn ok pair (by omega) hf hb
    exact (by omega : i+2 ≤ i+3).trans (bound.trans (le_max_right _ _))

private theorem ring_index_le {n d i : ℕ} {P : Pattern n d} (hp : P ∈ rings n d i) :
    i ≤ max n 1 := by
  obtain rfl | rfl | i := i
  · exact Nat.zero_le _
  · exact le_max_right _ _
  · obtain ⟨z, _⟩ := mem_longPins.mp hp
    have hn := Fintype.card_le_of_injective z.1 z.1.injective
    simp only [Fintype.card_fin] at hn
    exact (by omega : i+2 ≤ n).trans (le_max_left _ _)

namespace Ensemble

theorem length_of_cyclic_budget {d k : ℕ} (E : Ensemble) {l : Filter ℕ}
    (τ : (n : ℕ) → socket n (d+1) → socket n (d+1))
    (project : (n : ℕ) → E.Sample n → Config (d+1) n)
    (tape : (n : ℕ) → E.Sample n → StarTape (Fin n) (Fin k) (d+1))
    (turn : ∀ᶠ n in l, Function.Involutive (τ n))
    (hvalid : ∀ᶠ n in l, ∀ ω, 0 < E.weight n ω →
      viable (tape n ω) ∧ agrees (tape n ω) (mate (τ n) (project n ω)))
    (hr : records E τ project (readBan E tape (menuRule k (d+1))))
    {C C₀ : ℝ} {err : ℕ → ℝ} (he : Tendsto err l (𝓝 0))
    (hmass : ∀ᶠ n in l, (∑ ω, E.weight n ω) ≤ C₀)
    (hb : ∀ᶠ n in l, (∑ ω, E.weight n ω *
      cyclicCount (tape n ω) (mate (τ n) (project n ω))) ≤ C)
    (hloss : ∀ᶠ n in l,
      (∑ ω, if (∀ i, E.count n ω i = 0) ∧ ¬E.keep n ω then E.weight n ω else 0) ≤ err n) :
    E.LengthBound l := by
  let B (n : ℕ) (ω : E.Sample n) := if E.weight n ω = 0 then max n 1 else
    max 1 (cyclicCount (tape n ω) (mate (τ n) (project n ω)))
  refine ⟨B, C₀+C, err, he, ?_⟩
  filter_upwards [turn, hvalid, hmass, hb, hloss] with n hturn valid mass budget loss
  let Cyc (ω : E.Sample n) := cyclicCount (tape n ω) (mate (τ n) (project n ω))
  refine ⟨?_, ?_, loss⟩
  · refine le_trans (b := ∑ ω, E.weight n ω * (1 + (Cyc ω : ℝ))) (sum_le_sum fun ω _ => ?_) ?_
    · by_cases h : E.weight n ω = 0
      · simp [h]
      have hB : (B n ω : ℝ) ≤ 1 + (Cyc ω : ℝ) := by
        have hn : max 1 (Cyc ω) ≤ 1 + Cyc ω := max_le (by omega) (by omega)
        rw [show B n ω = max 1 (Cyc ω) by simp [B, Cyc, h]]
        exact_mod_cast hn
      exact mul_le_mul_of_nonneg_left hB (E.nonneg n ω)
    · simp only [mul_add,mul_one,sum_add_distrib]
      exact add_le_add mass budget
  · intro ω i hi
    rw [hr] at hi
    obtain ⟨P,hP⟩ := card_pos.mp (Nat.pos_of_ne_zero hi)
    obtain ⟨hring, hf, hb'⟩ := mem_filter.mp hP
    by_cases h : E.weight n ω = 0
    · rw [show B n ω = max n 1 by simp [B, h]]
      exact ring_index_le hring
    · rw [show B n ω = max 1 (Cyc ω) by simp [B, Cyc, h]]
      obtain ⟨ok, pair⟩ := valid ω (lt_of_le_of_ne (E.nonneg n ω) (Ne.symm h))
      exact banned_index_le (tape n ω) (τ n) (project n ω) hturn ok pair hring hf hb'

end Ensemble
end Response.Regular.PairingLimit
