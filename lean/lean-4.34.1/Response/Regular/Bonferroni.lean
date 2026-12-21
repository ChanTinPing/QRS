module

public import Response.Regular.Occupancy
@[expose] public section

noncomputable section
namespace Response.Regular

/-- Recursion after exposing the first draw from the designated colours. -/
def evolves (p : ℝ) (F : ℕ → ℕ → ℝ) : Prop :=
  ∀ r j, F (r+1) (j+1) = (1-(r+1:ℝ)*p)*F (r+1) j + (r+1:ℝ)*p*F r j

theorem evolves.compare {p : ℝ} {F G : ℕ → ℕ → ℝ} (f : evolves p F) (g : evolves p G)
    (z : ∀ j, F 0 j ≤ G 0 j) (start : ∀ r, F r 0 ≤ G r 0)
    (hp : 0 ≤ p) (r j : ℕ) (cap : r*p ≤ 1) : F r j ≤ G r j := by
  induction j generalizing r with
  | zero => exact start r
  | succ j ih =>
    cases r with
    | zero => exact z _
    | succ r =>
      rw [f, g]
      rw [Nat.cast_succ] at cap
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _ (by simpa using cap)) (sub_nonneg.mpr cap))
        (mul_le_mul_of_nonneg_left (ih r (by nlinarith)) (by positivity))

theorem evolves_Z (p : ℝ) : evolves p (Z p) := by
  intro r j
  simp only [Z,hit]
  ring

theorem evolves_Y (p : ℝ) : evolves p (Y p) := by
  intro r j
  cases r
  · simp [Y,Z,hit]
  · simp only [Y,Z,hit,Nat.succ_sub_one,Nat.cast_succ]
    ring

/-- First three binomial moment terms. -/
def term₁ (p : ℝ) (r j : ℕ) := (r:ℝ)*(1-p)^j
def term₂ (p : ℝ) (r j : ℕ) := (r:ℝ)*(r-1:ℝ)/2*(1-2*p)^j
def term₃ (p : ℝ) (r j : ℕ) := (r:ℝ)*(r-1:ℝ)*(r-2:ℝ)/6*(1-3*p)^j

theorem evolves_terms (p a b c : ℝ) :
    evolves p (fun r j => a*term₁ p r j + b*term₂ p r j + c*term₃ p r j) := by
  intro r j
  simp only [term₁,term₂,term₃,Nat.cast_succ,pow_succ]
  ring

theorem Z_bounds {p : ℝ} (hp : 0 ≤ p) (r j : ℕ) (cap : r*p ≤ 1) :
    term₁ p r j - term₂ p r j ≤ Z p r j ∧ Z p r j ≤ term₁ p r j := by
  constructor
  · have h := (evolves_terms p 1 (-1) 0).compare (evolves_Z p)
      (by simp [term₁,term₂,term₃,Z,hit])
      (by
        intro k
        cases k with
        | zero => simp [term₁,term₂,term₃,Z,hit]
        | succ k =>
          simp only [term₁,term₂,term₃,Z,hit,pow_zero,Nat.cast_succ]
          cases k with
          | zero => norm_num
          | succ k => rw [Nat.cast_succ]; nlinarith [Nat.cast_nonneg (α:=ℝ) k])
      hp r j cap
    simpa [sub_eq_add_neg] using h
  · have h := (evolves_Z p).compare (evolves_terms p 1 0 0)
      (by simp [term₁,Z,hit])
      (by intro k; cases k <;> simp [Z,hit,term₁])
      hp r j cap
    simpa using h

theorem Y_bounds {p : ℝ} (hp : 0 ≤ p) (r j : ℕ) (cap : r*p ≤ 1) :
    term₂ p r j - 2*term₃ p r j ≤ Y p r j ∧ Y p r j ≤ term₂ p r j := by
  constructor
  · have h := (evolves_terms p 0 1 (-2)).compare (evolves_Y p)
      (by simp [term₂,term₃,Y,Z,hit])
      (by
        intro k
        match k with
        | 0 | 1 | 2 | 3 => norm_num [Y,Z,hit,term₂,term₃]
        | k+4 =>
          simp only [Y,Z,hit,term₂,term₃,pow_zero,
            Nat.succ_sub_one,Nat.cast_succ]
          rw [← sub_nonneg]
          ring_nf
          positivity)
      hp r j cap
    simpa [sub_eq_add_neg] using h
  · have h := (evolves_Y p).compare (evolves_terms p 0 1 0)
      (by simp [term₂,Y,Z,hit])
      (by
        intro k
        match k with
        | 0 | 1 => norm_num [Y,Z,hit,term₂]
        | k+2 =>
          simp [Y,Z,hit,term₂]
          nlinarith [Nat.cast_nonneg (α:=ℝ) k])
      hp r j cap
    simpa using h

end Response.Regular
