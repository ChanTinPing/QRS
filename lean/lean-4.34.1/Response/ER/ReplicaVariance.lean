module

public import Response.ER.Replica
public import Response.ER.PinBudget
@[expose] public section
open Finset
noncomputable section
namespace Response.ER.Pins
open Probe (avg)
variable {W I : Type} [Fintype W] [Fintype I]

theorem charge (a b c d t : ℝ) (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) :
    2*t*(a*b) ≤ (2*t*(c*d) + 2*t^2) + ((a-c)^2 + (b-d)^2) := by
  have hb' : b^2 ≤ 1 := pow_le_one₀ hb.1 hb.2
  have hc' : c^2 ≤ 1 := pow_le_one₀ hc.1 hc.2
  linarith [sq_nonneg (a-c-t*b),sq_nonneg (b-d-t*c),
    mul_le_mul_of_nonneg_left hb' (sq_nonneg t),mul_le_mul_of_nonneg_left hc' (sq_nonneg t)]

variable (μ : Probe.Law I) (p : Probe.Law W) (x y : I → Query W)
def variation :=
  avg p (fun v => avg p (fun w => (overlap μ x y v w - center μ p x y)^2))

theorem expand :
    variation μ p x y =
      avg p (fun v => avg p (fun w => overlap μ x y v w ^ 2)) - center μ p x y ^2 := by
  have he (a b : ℝ) : (a-b)^2 = a^2 + (-2*b)*a + b^2 := by ring
  unfold variation
  simp only [he,Probe.add,Probe.scale,Probe.avg_const,overlap_mean]
  ring

theorem variance (t : ℝ) :
    2*t*variation μ p x y ≤ 2*t^2 + (cost μ x p + cost μ y p) := by
  have h (i j : I) : 2*t*(pair p (x i) (x j)*pair p (y i) (y j)) ≤
      (2*t*((prob p (x i)*prob p (y i))*(prob p (x j)*prob p (y j))) + 2*t^2) +
      (cov p (x i) (x j)^2 + cov p (y i) (y j)^2) := by
    rw [mul_mul_mul_comm (prob p (x i))]
    have hc : 0 ≤ prob p (x i) * prob p (x j) ∧ prob p (x i) * prob p (x j) ≤ 1 :=
      ⟨mul_nonneg (mem _ _).1 (mem _ _).1,
       (mul_le_of_le_one_left (mem p (x j)).1 (mem p (x i)).2).trans (mem _ _).2⟩
    exact charge _ _ _ _ _ (pair_mem p _ _) hc
  have hh := Probe.mono μ fun i => Probe.mono μ (h i)
  simp only [Probe.add,Probe.scale,Probe.avg_const] at hh
  rw [expand,overlap_second,sq (center _ _ _ _),center,avg_mul μ]
  unfold cost
  simp only [Probe.scale]
  linarith
end Response.ER.Pins
