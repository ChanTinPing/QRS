module

public import Response.QRS.Gram.Core
@[expose] public section

/-!
# Reverse insertion for signed records

Two insertions may be distinct and need not commute. Their only algebraic
hypothesis is that they are adjoint for the chosen symmetric kernel.
A subsequence of subquadratic energy growth suffices.
-/

noncomputable section
namespace Response.QRS.Gram
open Finset Real

def Subquadratic (a : ℕ → ℝ) : Prop := ∀ r : ℝ, 0 < r → ∃ n : ℕ, a n < r * (n:ℝ)^2

theorem of_affine {a : ℕ → ℝ} {u v : ℝ} (ha : ∀ n : ℕ, a n ≤ u + v*n) :
    Subquadratic a := by
  intro r hr
  obtain ⟨m,hm⟩ := exists_nat_gt ((|u|+|v|)/r)
  rw [div_lt_iff₀ hr] at hm
  refine ⟨m+1,(ha _).trans_lt ?_⟩
  have h1 : 1 ≤ ((m+1:ℕ):ℝ) := by simp
  have h2 : |u|+|v| < ((m+1:ℕ):ℝ)*r := by
    rw [Nat.cast_succ]
    linarith only [hm,hr]
  have h3 := mul_lt_mul_of_pos_right h2 (show 0 < ((m+1:ℕ):ℝ) by positivity)
  have h4 := mul_le_mul_of_nonneg_left h1 (abs_nonneg u)
  have h5 := mul_le_mul_of_nonneg_right (le_abs_self v) (Nat.cast_nonneg (α:=ℝ) (m+1))
  linarith only [h3,h4,h5,le_abs_self u]

theorem convex_decay {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hg : Subquadratic a)
    (hc : ∀ n, a (n+1)^2 ≤ a n * a (n+2)) :
    a 1 ≤ a 0 := by
  have hh (n : ℕ) : 2*√(a (n+1)) ≤ √(a n)+√(a (n+2)) := by
    have h : a (n+1) ≤ √(a n)*√(a (n+2)) := by
      rw [← sqrt_mul (ha n)]
      exact le_sqrt_of_sq_le (hc n)
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [sq_sqrt (ha (n+1)),sq_nonneg (√(a n)-√(a (n+2))),h]
  by_contra! hf
  let d := √(a 1)-√(a 0)
  have hd : 0 < d := sub_pos.mpr ((Real.sqrt_lt_sqrt (ha 0)) hf)
  have hstep (n : ℕ) : d ≤ √(a (n+1))-√(a n) := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => linarith only [hh n,ih]
  have hgrow (n : ℕ) : d*n ≤ √(a n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ];linarith only [ih,hstep n]
  obtain ⟨n,hn⟩ := hg (d^2) (by positivity)
  have hb := pow_le_pow_left₀ (by positivity) (hgrow n) 2
  rw [mul_pow,sq_sqrt (ha n)] at hb
  exact not_lt_of_ge hb hn

variable {X ι : Type} [Fintype ι]

def alternate (M N : X → X) : ℕ → X → X
  | 0 => id
  | n+1 => fun x => if Even n then M (alternate M N n x) else N (alternate M N n x)

variable {K : X → X → ℝ} {c : ι → ℝ} {M N : X → X}

theorem adj_step (hs : ∀ u v, K u v = K v u)
    (had : ∀ u v, K (M u) v = K u (N v)) (i : ℕ) (u v : X) :
    K (alternate M N (i+1) u) (alternate M N (i+1) v) =
      K (alternate M N i u) (alternate M N (i+2) v) := by
  by_cases hi : Even i
  · simp only [alternate,Nat.even_add_one,hi,not_true_eq_false,ite_true,ite_false,had]
  simp only [alternate,Nat.even_add_one,hi,not_false_eq_true,ite_true,ite_false]
  rw [hs,← had,hs]

theorem Positive.reverse (hp : Positive K) (hs : ∀ u v, K u v = K v u)
    (had : ∀ u v, K (M u) v = K u (N v)) (hc : ∑ i, c i = 0)
    (x : ι → X)
    (hg : Subquadratic (fun n => energy K c (fun i => alternate M N n (x i)))) :
    energy K c (fun i => M (x i)) ≤ energy K c x := by
  have h := convex_decay (fun n => hp _ _ (fun i => alternate M N n (x i)) hc) hg (by
    intro n
    have t := hp.cauchy hs hc (fun i => alternate M N n (x i))
      (fun i => alternate M N (n+2) (x i))
    simpa only [energy,cross,adj_step hs had n] using t)
  simpa [alternate] using h

#print axioms Positive.reverse
end Response.QRS.Gram
