module

public import Response.ER.ChannelMean
public import Response.ER.NearLetter
public import Response.ER.Marked
@[expose] public section
open Finset Real
noncomputable section
namespace Response.ER.Channel
variable {I : Type} [Fintype I] {k : ℕ} (μ : Probe.Law I) (P : I → Letter k)

structure Near : Prop where
  size : 2 ≤ k
  first : ∀ a, Probe.avg μ (fun i => (P i).p a) ≤ 1/k
  second : ∀ a, 0.9999/k ≤ Probe.avg μ (fun i => (P i).p a ^ 2)

theorem sub (f g : I → ℝ) :
    Probe.avg μ (fun i => f i - g i) = Probe.avg μ f - Probe.avg μ g := by
  simp only [Probe.avg,mul_sub,sum_sub_distrib]

variable {μ P} {a b : Fin k}
theorem Near.aff (h : Near μ P) (hab : b ≠ a) :
    fpair μ P a b ≤ 1-1.97/k := by
  have he := Probe.mono μ (fun i => f_max (P i) hab)
  simp only [Probe.add,sub,Probe.scale,Probe.avg_const] at he
  unfold fpair
  apply he.trans
  have hx := h.first a
  have hy := h.first b
  have ha := h.second a
  have hb := h.second b
  simp only [div_eq_mul_inv,one_mul] at hx hy ha hb ⊢
  linarith [show 0 ≤ (k:ℝ)⁻¹ by positivity]

theorem sum_mean (n : ℕ) (s : Finset (Fin k)) (g : Fin k → List (Letter k) → ℝ) :
    mean μ P n (fun ps => ∑ i ∈ s, g i ps) = ∑ i ∈ s, mean μ P n (g i) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    have h (ps : List (Letter k)) :
        Probe.avg μ (fun i => ∑ j ∈ s, g j (P i :: ps)) =
        ∑ j ∈ s, Probe.avg μ (fun i => g j (P i :: ps)) := by
      simp only [Probe.avg,mul_sum]
      rw [sum_comm]
    simp only [mean,h]
    exact ih (fun j ps => Probe.avg μ (fun i => g j (P i :: ps)))

theorem Near.finite (h : Near μ P) (n : ℕ) (a : Fin k) :
    mean μ P n (fun ps => read ps a) ≤
      n * (1-1.97/(k:ℝ))^(n-1) * ∑ b ∈ univ.erase a, input μ P b := by
  have he := order μ P n (fun ps _ => mark ps a)
  apply he.trans
  rw [sum_mean,mul_sum]
  apply sum_le_sum
  intro b hb
  have hab := (mem_erase.mp hb).1
  apply (cross_mean μ P a b hab n).trans
  rw [mul_right_comm (n:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (fpair_nn μ P a b) (h.aff hab) _) (by positivity)) (input_nn μ P b)
end Response.ER.Channel
