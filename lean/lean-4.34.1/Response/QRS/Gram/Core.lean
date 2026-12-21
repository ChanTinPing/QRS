module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Signed record tests

A symmetric kernel need only be positive on finite substitutions with
zero total mass. No definiteness or finite-rank hypothesis is required.
-/

noncomputable section
namespace Response.QRS.Gram
open Finset Real

def entropy (x : ℝ) := x * Real.log x

variable {X ι : Type} [Fintype ι]

def cross (K : X → X → ℝ) (c : ι → ℝ) (x y : ι → X) :=
  ∑ i, ∑ j, c i * c j * K (x i) (y j)

def energy (K : X → X → ℝ) (c : ι → ℝ) (x : ι → X) := cross K c x x

def Positive (K : X → X → ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (c : ι → ℝ) (x : ι → X), (∑ i, c i) = 0 → 0 ≤ energy K c x

variable {K : X → X → ℝ} {c : ι → ℝ}

theorem cross_symm (hs : ∀ u v, K u v = K v u) (c : ι → ℝ) (x y : ι → X) :
    cross K c x y = cross K c y x := by
  unfold cross
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [hs,mul_comm (c j)]

theorem Positive.quadratic (hp : Positive K) (hs : ∀ u v, K u v = K v u)
    (hc : ∑ i, c i = 0) (x y : ι → X) (a b : ℝ) :
    0 ≤ a^2 * energy K c x + 2*a*b*cross K c x y + b^2*energy K c y := by
  let w : Fin 2 → ℝ := ![a,b]
  let z : Fin 2 → ι → X := ![x,y]
  have hw : ∑ i : Fin 2 × ι, w i.1 * c i.2 = 0 := by
    simp only [Fintype.sum_prod_type,← mul_sum,hc,mul_zero,sum_const_zero]
  have h := hp _ _ (fun i => z i.1 i.2) hw
  have h' : 0 ≤ ∑ i, ∑ j, w i * w j * cross K c (z i) (z j) := by
    convert h using 1
    unfold energy cross
    simp only [Fintype.sum_prod_type,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => sum_congr rfl fun m _ => by
      ring
  simp only [Fin.sum_univ_two,w,z,Matrix.cons_val_zero,Matrix.cons_val_one,
    cross_symm hs c y x] at h'
  unfold energy
  linarith only [h']

theorem quadratic_discr {u v w : ℝ} (hu : 0 ≤ u)
    (h : ∀ a b : ℝ, 0 ≤ a^2*u + 2*a*b*v + b^2*w) :
    v^2 ≤ u*w := by
  rcases hu.eq_or_lt with h0|h0
  · rw [← h0, zero_mul]
    have hf := h (-(w+1)/2) v
    rw [← h0] at hf
    linarith only [hf]
  exact le_of_mul_le_mul_left (a := u) (by linarith only [h (-v) u]) h0

theorem Positive.cauchy (hp : Positive K) (hs : ∀ u v, K u v = K v u)
    (hc : ∑ i, c i = 0) (x y : ι → X) :
    (cross K c x y)^2 ≤ energy K c x * energy K c y :=
  quadratic_discr (hp _ _ x hc) (hp.quadratic hs hc x y)

#print axioms Positive.cauchy
end Response.QRS.Gram
