module

public import ERMixEdge
@[expose] public section

/-! The coordinate terms extract the entire entropy gain. Only the
quadratic block needs a two-colour moment. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical
open Response.ER.Reverse (avg_sub avg_right)
variable {k : ℕ} (G : Chart.Grid k) (hk : 2 ≤ k)

def g (a : Fin k) := (k:ℝ) * avg G.joint (fun z => gain (P G a z))

theorem pair_sq (f : G.D × G.X → ℝ) :
    pair G (fun x y => f x * f y) = (avg G.joint f)^2 := by
  simp only [pair,Probe.scale,avg_right,sq]

theorem pair_dot :
    (k:ℝ)^2 * pair G (dot G) = ∑ _a : Fin k, r G ^ 2 := by
  unfold dot
  simp only [pair,avg_sum,Probe.scale,avg_right,avg_P,r,mul_sum,sq]
  exact sum_congr rfl fun i _ => mul_mul_mul_comm _ _ _ _

theorem pair_second :
    (k:ℝ)^2 * pair G (fun x y => dot G x y ^ 2) = ∑ a, ∑ b, t G a b ^ 2 := by
  have e (x y : G.D × G.X) : dot G x y ^ 2 =
      ∑ a, ∑ b, (P G a x * P G b x) * (P G a y * P G b y) := by
    rw [sq,dot,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun b _ => mul_mul_mul_comm _ _ _ _
  simp only [pair,e,avg_sum,Probe.scale,avg_right,mul_sum,t,sq]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _

theorem pair_coordinate (a : Fin k) :
    g G a ^ 2 ≤ (k:ℝ)^2 * pair G (fun x y => gain (P G a x * P G a y)) := by
  rw [g,mul_pow,← pair_sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact Probe.mono _ fun x => Probe.mono _ fun y => gain_mul (P_unit G a x) (P_unit G a y)

theorem pair_tail (s : Finset (Fin k)) :
    ∑ a ∈ s, (g G a ^ 2 - t G a a ^ 2/2) ≤
      (k:ℝ)^2 * pair G (fun x y => gain (dot G x y)) - (∑ a, ∑ b, t G a b ^ 2)/2 := by
  have h : pair G (fun x y => ∑ a ∈ s, (gain (P G a x * P G a y) -
      (P G a x * P G a y)^2 / 2)) ≤
      pair G (fun x y => gain (dot G x y) - dot G x y ^ 2/2) :=
    Probe.mono _ fun x => Probe.mono _ fun y =>
      gain_block _ (fun a => mul_nonneg (P_unit G a x).1 (P_unit G a y).1) (dot_unit G x y).2 s
  have diag (a : Fin k) :
      (k:ℝ)^2 * pair G (fun x y => (P G a x * P G a y)^2) = t G a a ^ 2 := by
    simp only [mul_pow]
    rw [pair_sq,t,mul_pow]
    simp only [sq]
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg (k:ℝ))
  simp only [pair,avg_sum,avg_sub,div_eq_mul_inv,avg_right,mul_sum,mul_sub,
    ← mul_assoc ((k:ℝ)^2)] at hh
  rw [← pair_second]
  simp only [pair,div_eq_mul_inv] at diag ⊢
  apply le_trans _ hh
  apply sum_le_sum
  intro a _
  rw [diag]
  exact sub_le_sub (pair_coordinate G a) le_rfl

#print axioms pair_tail
end Response.ERLower.Mixed
