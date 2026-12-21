module

public import Response.ER.Star
public import Mathlib.Analysis.Real.Sqrt
@[expose] public section
open Finset Real
noncomputable section
namespace Response.ER.Channel
variable {k : ℕ}
structure Letter (k : ℕ) where
  p : Fin k → ℝ
  nn : ∀ a, 0 ≤ p a
  sub : ∑ a, p a ≤ 1

theorem Letter.le (p : Letter k) (i : Fin k) : p.p i ≤ 1 :=
  (single_le_sum (f := p.p) (fun j _ => p.nn j) (mem_univ i)).trans p.sub

def step (p : Letter k) (f : State k → ℝ) (s : State k) :=
  (1-∑ a, p.p a) * f s + ∑ a, p.p a * f (s.erase a)
def E : List (Letter k) → (State k → ℝ) → ℝ
  | [], f => f univ
  | p::ps, f => E ps (step p f)
def Z (ps : List (Letter k)) := E ps live
def X (ps : List (Letter k)) (a : Fin k) := E ps (fun s => if s = {a} then 1 else 0)
def A (ps : List (Letter k)) (a : Fin k) := E ps (fun s => if a ∈ s then 1 else 0)
def C (ps : List (Letter k)) (a b : Fin k) :=
  E ps (fun s => if a ∈ s ∧ b ∉ s then 1 else 0)

theorem mono (ps : List (Letter k)) {f g : State k → ℝ} (h : ∀ s, f s ≤ g s) :
    E ps f ≤ E ps g := by
  induction ps generalizing f g with
  | nil => exact h _
  | cons p ps ih =>
    apply ih
    intro s
    exact add_le_add (mul_le_mul_of_nonneg_left (h s) (sub_nonneg.mpr p.sub))
      (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h _) (p.nn a))

theorem linear (ps : List (Letter k)) (x y : ℝ) (f g : State k → ℝ) :
    E ps (fun s => x * f s + y * g s) = x * E ps f + y * E ps g := by
  induction ps generalizing f g with
  | nil => rfl
  | cons p ps ih =>
    have he : step p (fun s => x*f s + y*g s) =
        fun s => x*step p f s + y*step p g s := by
      funext s
      have hr (a : Fin k) : p.p a * (x*f (s.erase a)+y*g (s.erase a)) =
          x * (p.p a * f (s.erase a)) + y * (p.p a * g (s.erase a)) := by ring
      simp only [step,hr,sum_add_distrib,← mul_sum]
      ring
    rw [E,he,ih,E,E]

theorem const (ps : List (Letter k)) (x : ℝ) : E ps (fun _ => x) = x := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have he : step p (fun _ => x) = fun _ => x := by
      funext s; unfold step; rw [← sum_mul]; ring
    rw [E,he,ih]

theorem nn (ps : List (Letter k)) {f : State k → ℝ} (h : ∀ s, 0 ≤ f s) :
    0 ≤ E ps f := (const ps 0).ge.trans (mono ps h)

theorem sumE (ps : List (Letter k)) (I : Finset (Fin k)) (f : Fin k → State k → ℝ) :
    E ps (fun s => ∑ i ∈ I, f i s) = ∑ i ∈ I, E ps (f i) := by
  induction I using Finset.induction_on with
  | empty => simp [const]
  | @insert i I hi ih =>
    simp only [sum_insert hi,← ih]
    simpa using linear ps 1 1 (f i) (fun s => ∑ j ∈ I, f j s)
end Response.ER.Channel
