module

public import Response.QRS.Gram.Chart
@[expose] public section

/-!
# Removing comparison coordinates

If a chart loses a finite bank of coordinates, the energy of every
centered raw record test decreases.  The two chart scales can differ.
The difference of dot products, not an order on individual entries,
is the certificate.
-/
noncomputable section
namespace Response.QRS.Gram
open Finset Real

variable {X ι I J K : Type} [Fintype ι] [Fintype I] [Fintype J] [Fintype K]

theorem mul_dot_energy (v : X → K → ℝ) (p : X → X → ℝ)
    (x : ι → X) (c : ι → ℝ) :
    energy (fun a b => p a b * dot v a b) c x =
    ∑ k, energy p (fun i => v (x i) k * c i) x := by
  simp only [energy,cross]
  rw [sum_comm (s := (univ : Finset K))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := (univ : Finset K))]
  apply sum_congr rfl
  intro j _
  rw [dot,mul_sum,mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem powers_project (w : X → I → ℝ) (u : X → J → ℝ) (v : X → K → ℝ)
    (hv : ∀ a b, dot w a b = dot u a b + dot v a b)
    (x : ι → X) (n : ℕ) (c : ι → ℝ) :
    energy (fun a b => dot u a b ^ n) c x ≤ energy (fun a b => dot w a b ^ n) c x := by
  induction n generalizing c with
  | zero => simp only [pow_zero,le_refl]
  | succ n ih =>
    have h := sum_le_sum (s := univ) fun k _ => ih (fun i => u (x i) k * c i)
    have g : 0 ≤ ∑ k, energy (fun a b => dot w a b ^ n)
        (fun i => v (x i) k * c i) x :=
      sum_nonneg fun _ _ => dot_powers w x n _
    rw [← mul_dot_energy, ← mul_dot_energy] at h
    rw [← mul_dot_energy] at g
    apply le_trans h
    have heq : energy (fun a b => dot w a b ^ (n+1)) c x =
        energy (fun a b => dot w a b ^ n * dot u a b) c x +
        energy (fun a b => dot w a b ^ n * dot v a b) c x := by
      simp only [energy,cross, pow_succ, hv, mul_add, sum_add_distrib]
    rw [heq]
    exact le_add_of_nonneg_right g

theorem log_project {b d : X → X → ℝ}
    (s t : X → ℝ) (w : X → I → ℝ) (u : X → J → ℝ) (v : X → K → ℝ)
    (hs : ∀ a, 0 < s a) (ht : ∀ a, 0 < t a)
    (hw : ∀ a, dot w a a < 1) (hu : ∀ a, dot u a a < 1)
    (hb : ∀ a z, b a z = s a * s z * (1 - dot w a z))
    (hd : ∀ a z, d a z = t a * t z * (1 - dot u a z))
    (hv : ∀ a z, dot w a z = dot u a z + dot v a z)
    (x : ι → X) {c : ι → ℝ} (hc : ∑ i, c i = 0) :
    energy (logCost d) c x ≤ energy (logCost b) c x := by
  exact hasSum_le (fun n => div_le_div_of_nonneg_right
    (powers_project w u v hv x (n+1) c) (by positivity))
    (log_series t u ht hu hd x hc) (log_series s w hs hw hb x hc)

#print axioms powers_project
#print axioms log_project
end Response.QRS.Gram
