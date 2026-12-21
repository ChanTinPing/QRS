module

public import Response.QRS.Gram.Reverse
@[expose] public section

/-!
# Linear log growth from a one-record potential
-/
noncomputable section
namespace Response.QRS.Gram
open Finset Real

variable {X ι : Type} [Fintype ι] {K : X → X → ℝ}
  {M N : X → X} {L : X → ℝ} {C : ℝ}

theorem alternate_bound (hf : ∀ u, L (M u) ≤ L u + C)
    (hb : ∀ u, L (N u) ≤ L u + C) (n : ℕ) (x : X) :
    L (alternate M N n x) ≤ L x + C*n := by
  induction n with
  | zero => simp [alternate]
  | succ n ih =>
    rw [alternate,Nat.cast_succ]
    split
    · linarith only [ih,hf (alternate M N n x)]
    · linarith only [ih,hb (alternate M N n x)]

theorem linear_growth (hl : ∀ u v, |K u v| ≤ L u + L v)
    (hf : ∀ u, L (M u) ≤ L u + C) (hb : ∀ u, L (N u) ≤ L u + C)
    (c : ι → ℝ) (x : ι → X) :
    Subquadratic (fun n => energy K c (fun i => alternate M N n (x i))) := by
  refine of_affine (u := ∑ i, ∑ j, |c i*c j| *(L (x i)+L (x j)))
    (v := ∑ i, ∑ j, |c i*c j| *(2*C)) ?_
  intro n
  simp only [energy,cross,sum_mul,←sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  have h := hl (alternate M N n (x i)) (alternate M N n (x j))
  have hu := h.trans (add_le_add (alternate_bound hf hb n (x i)) (alternate_bound hf hb n (x j)))
  refine (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans ?_
  exact le_of_eq (by ring)

theorem Positive.nonexpansive (hp : Positive K) (hs : ∀ u v, K u v = K v u)
    (had : ∀ u v, K (M u) v = K u (N v))
    (hl : ∀ u v, |K u v| ≤ L u + L v) (hf : ∀ u, L (M u) ≤ L u + C)
    (hb : ∀ u, L (N u) ≤ L u + C) {c : ι → ℝ} (hc : ∑ i, c i = 0) (x : ι → X) :
    energy K c (fun i => M (x i)) ≤ energy K c x :=
  hp.reverse hs had hc x (linear_growth hl hf hb c x)

#print axioms Positive.nonexpansive
end Response.QRS.Gram
