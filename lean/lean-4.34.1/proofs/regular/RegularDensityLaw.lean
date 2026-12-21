module

public import RegularActualPort
public import RegularPlantedLimit
public import RegularDensityLength
@[expose] public section

/-! A common finite sample space for both planted laws. A further
restriction is allowed after testing all forbidden cycles. -/
open Filter Finset Response.ER.Profile
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted

open Marked SelfClass Residual

variable {W A : Type} [Fintype W] [DecidableEq W] {d : ℕ}
    (τ : (n : ℕ) → socket n d → socket n d) (rev : A → A) (port : W → Fin d → A)
    (tilt : ℕ → (W → ℕ) → ℝ) (π : W → ℝ)

structure Normalized : Prop where
  nn : ∀ n h, 0 ≤ tilt n h
  support : ∀ᶠ n in admissible d, ∀ y : Fin n → W, tilt n (histogram y) ≠ 0 →
    ∀ w, π w = 0 → histogram y w = 0
  central : Central (d:=d) tilt π
  total : Tendsto (fun n => ∑ ω, density (τ n) rev port (tilt n) ω)
    (admissible d) (𝓝 1)

variable (ban : BanRule d W) (good : (n : ℕ) → Sample W n d → Prop)
    (nn : ∀ n h, 0 ≤ tilt n h)

def violations (n : ℕ) (ω : Sample W n d) (i : ℕ) : ℕ :=
  ((rings n d i).filter fun P => fits (τ n) ω.2 P ∧ ban n P ω.1).card

def law (h : ∀ n t, 0 ≤ tilt n t) : Ensemble where
  Sample n := Sample W n d
  finite _ := inferInstance
  weight n := density (τ n) rev port (tilt n)
  nonneg n ω := by unfold density; split; exact h _ _; exact le_rfl
  count := violations τ ban
  keep n ω := 0 < density (τ n) rev port (tilt n) ω ∧ good n ω ∧ ∀ i, violations τ ban n ω i = 0
  clear _ _ hω := hω.2.2

theorem law_records : records (law τ rev port tilt ban good nn) τ (fun _ ω => ω.2)
    (readBan _ (fun _ ω => ω.1) ban) := by
  intro n ω i
  apply congrArg Finset.card
  ext P
  rw [mem_filter, mem_filter]
  rfl

theorem law_loss (n : ℕ) :
    let E := law τ rev port tilt ban good nn
    (∑ ω, if (∀ i, E.count n ω i = 0) ∧ ¬E.keep n ω then E.weight n ω else 0) ≤
      ∑ ω : Sample W n d, if good n ω then 0 else density (τ n) rev port (tilt n) ω := by
  intro E
  refine sum_le_sum fun ω _ => ?_
  have h := E.nonneg n ω
  change _ ≤ if good n ω then 0 else E.weight n ω
  split
  · rename_i hω
    split
    · rename_i hg
      exact le_of_not_gt fun hpos => hω.2 ⟨hpos,hg,hω.1⟩
    · exact le_rfl
  · split <;> first | exact h | exact le_rfl

#print axioms law_loss
end Response.Regular.PairingLimit.Planted
