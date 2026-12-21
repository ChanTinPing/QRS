module

public import Response.Regular.StepNorm
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {B Ω : Type*} [Fintype B] [Fintype Ω] [DecidableEq B] {d : ℕ}

def positiveRatio (x y : ℝ) := if 0 < x then x / y else 1

theorem positive_ratio {x y : ℝ} (hy : 0 < y) :
    0 < positiveRatio x y ∧ x ≤ y * positiveRatio x y := by
  unfold positiveRatio
  split
  · rename_i h
    rw [mul_div_cancel₀ _ hy.ne']
    exact ⟨div_pos h hy,le_rfl⟩
  · constructor <;> linarith

def localFactor (c : Ω → B) (ports : Ω → Fin d → B × B) (ρ : Ω → ℝ)
    (H J : B → B → ℝ) (hard rare : B → Bool) (t : ℝ) (μ : B → ℝ) (a : B) :=
  positiveRatio (fiber c (fun x => ρ x *
    (∏ i, wordTest H J hard rare t μ (ports x i).1 (ports x i).2 /
      stepNorm H J hard rare t (ports x i).1)) a) (fiber c ρ a)

def rarePenalty (u τ : ℝ) := 4/u * (τ*(2+1+log (1+4/τ)))

def gapEnergy (H J : B → B → ℝ) :=
  ∑ a, ∑ b, (√(H a b)-√(productTable J (out H) a b))^2

def localEstimate (c : Ω → B) (ports : Ω → Fin d → B × B) (ν ρ : Ω → ℝ)
    (H J : B → B → ℝ) (hard rare : B → Bool) (t : ℝ) (μ : B → ℝ) : Prop :=
  (∑ a, fiber c ν a * log (localFactor c ports ρ H J hard rare t μ a)) ≤
    (∑ a, cost (fiber c ν a) (fiber c ρ a))/4 + d*t/12*gapEnergy H J

end Response.Regular
