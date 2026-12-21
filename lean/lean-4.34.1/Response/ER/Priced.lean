module

public import Response.ER.ProbeLaw
@[expose] public section
open Finset Real
noncomputable section
namespace Response.ER.Reverse
open Probe (avg)
variable {I : Type} [Fintype I] (μ : Probe.Law I)

theorem avg_sub (f g : I → ℝ) :
    avg μ (fun i => f i - g i) = avg μ f - avg μ g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_right (f : I → ℝ) (c : ℝ) :
    avg μ (fun i => f i * c) = avg μ f * c := by
  simp only [avg,sum_mul,mul_assoc]

theorem avg_abs {f g : I → ℝ} (h : ∀ i, |f i| ≤ g i) :
    |avg μ f| ≤ avg μ g := by
  unfold avg
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (μ.nonneg i)]
  exact mul_le_mul_of_nonneg_left (h i) (μ.nonneg i)

def distance (r s : I → ℝ) := avg μ (fun i => |r i - avg μ r / avg μ s * s i|)

theorem priced {r s : I → ℝ} (hs : 0 < avg μ s) (g : I → I → ℝ)
    (h : ∀ i j, |r i*s j - r j*s i| ≤ g i j * avg μ s) :
    distance μ r s ≤ avg μ (fun i => avg μ (g i)) := by
  apply Probe.mono
  intro i
  have hh := avg_abs μ (h i)
  rw [avg_sub,Probe.scale,avg_right,avg_right] at hh
  apply le_of_mul_le_mul_right _ hs
  conv_lhs => rhs; rw [← abs_of_pos hs]
  rw [← abs_mul,sub_mul,mul_right_comm (_ / _),div_mul_cancel₀ _ hs.ne']
  exact hh
end Response.ER.Reverse
