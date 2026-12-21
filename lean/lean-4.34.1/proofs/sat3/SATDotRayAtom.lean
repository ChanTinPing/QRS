module

public import SATDotNorthCalc
public import Mathlib.Data.Nat.Choose.Basic
@[expose] public section

/-! Compress the physical finite kernel *before* the IQ coefficient 
comparison. Both signs and both boundary columns are kept. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom
open Finset

def bin (x : ℝ) (s h : ℕ) := (s.choose h : ℝ) * x^(s-h)

theorem bin_zero (x : ℝ) (s : ℕ) : bin x s 0 = x^s := by simp [bin]

theorem bin_over {x : ℝ} {s h : ℕ} (hs : s < h) : bin x s h = 0 := by
  simp [bin,Nat.choose_eq_zero_of_lt hs]

theorem bin_step (x : ℝ) (s h : ℕ) :
    bin x (s+1) (h+1) = x * bin x s (h+1) + bin x s h := by
  simp only [bin,Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub]
  by_cases hc : h < s
  · rw [show s-h = s-(h+1)+1 by omega, pow_succ]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : s < h+1)]
    simp

def inner (v : ℝ) : ℕ → ℕ → ℝ
  | 0, h => if h = 0 then 1 else 0
  | 1, h => if h = 0 then -v else if h = 1 then 1 else 0
  | _+2, 0 => 0
  | _+2, 1 => 0
  | r+2, h+2 => bin v r h

def Shift (v : ℝ) (L : ℕ → ℕ → ℝ) : Prop :=
  ∀ r h, L (r+1) (h+1) = v * L r (h+1) + L r h

theorem inner_shift (v : ℝ) : Shift v (inner v) := by
  intro r h
  match r,h with
  | 0,0 => simp [inner]
  | 0,h+1 => simp [inner]
  | 1,0 => simp [inner]
  | 1,1 => simp [inner,bin]
  | 1,h+2 => simp [inner,bin]
  | r+2,0 => simp [inner]
  | r+2,1 => simp [inner,bin_zero,pow_succ']
  | r+2,h+2 => exact bin_step v r h

def expand (u d : ℝ) (s : ℕ) (g : ℕ → ℝ) :=
  ∑ h∈range (s+1),bin u s h * d^h * g h

theorem expand_succ (u d : ℝ) (s : ℕ) (g : ℕ → ℝ) :
    expand u d (s+1) g = u * expand u d s g + d * expand u d s (fun h => g (h+1)) := by
  unfold expand
  rw [sum_range_succ' _ (s+1)]
  conv_rhs =>
    lhs
    rhs
    rw [sum_range_succ' _ s]
  conv_lhs =>
    lhs
    rw [sum_range_succ]
  conv_rhs =>
    rhs
    rw [sum_range_succ]
  have he :
      (∑ h∈range s, bin u (s+1) (h+1) * d^(h+1) * g (h+1)) =
      u * (∑ h∈range s, bin u s (h+1) * d^(h+1) * g (h+1)) +
      d * (∑ h∈range s, bin u s h * d^h * g (h+1)) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro h _
    rw [bin_step,pow_succ]
    ring
  dsimp only
  rw [he,bin_step,bin_over (Nat.lt_succ_self s),bin_zero,bin_zero,pow_succ u,pow_succ d]
  ring

def coeff (L : ℕ → ℕ → ℝ) (u v c : ℝ) (s r : ℕ) :=
  expand u (c+u*v) s (L r)

structure Series (L : ℕ → ℕ → ℝ) (u v c : ℝ) (A : ℕ → ℕ → ℝ) : Prop where
  init : ∀ r, A 0 r = L r 0
  edge : ∀ s, A (s+1) 0 = u * A s 0
  step : ∀ s r, A (s+1) (r+1) = u*A s (r+1) + c*A s r + v*A (s+1) r

theorem coeff_series (L : ℕ → ℕ → ℝ) (u v c : ℝ)
    (hs : Shift v L) (h0 : ∀ j, L 0 (j+1) = 0) :
    Series L u v c (coeff L u v c) := by
  refine ⟨fun r => ?_,fun s => ?_,fun s r => ?_⟩
  · simp [coeff,expand,bin]
  · unfold coeff
    rw [expand_succ]
    simp [expand,h0]
  · let d := c+u*v
    have e : expand u d s (fun h => L (r+1) (h+1)) =
        v * expand u d s (fun h => L r (h+1)) + expand u d s (L r) := by
      unfold expand
      rw [mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro h _
      dsimp only
      rw [hs r h]
      ring
    unfold coeff
    rw [expand_succ, expand_succ u _ s (L r),e]
    unfold d
    ring

theorem inner_series (u v c : ℝ) : Series (inner v) u v c (coeff (inner v) u v c) :=
  coeff_series _ _ _ _ (inner_shift v) (fun j => by simp [inner])

theorem outer_series (u v c : ℝ) : Series (bin v) u v c (coeff (bin v) u v c) :=
  coeff_series _ _ _ _ (bin_step v) (fun j => bin_over (by omega))

theorem series_unique {L : ℕ → ℕ → ℝ} {u v c : ℝ} {A B : ℕ → ℕ → ℝ}
    (hA : Series L u v c A) (hB : Series L u v c B) : A = B := by
  funext s r
  induction s generalizing r with
  | zero => rw [hA.init,hB.init]
  | succ s ih =>
    induction r with
    | zero => rw [hA.edge,hB.edge,ih]
    | succ r hr => rw [hA.step,hB.step,ih,ih,hr]

#print axioms inner_series
#print axioms outer_series
#print axioms series_unique
end Response.SATSign.Middle.NorthFinite.Atom

