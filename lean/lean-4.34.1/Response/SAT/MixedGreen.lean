module

public import Response.SAT.Pad
@[expose] public section
open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
namespace Response.SAT.Green
open Observation
variable {a b c d p q k : ℝ}

theorem mixed (h : ∀ x ∈ unit, ∀ y ∈ unit, 0 ≤ plane a b c d x y)
    (hi : ∀ x ∈ Ioc (0:ℝ) 1, ∀ y ∈ Ioc (0:ℝ) 1, 0 < plane a b c d x y)
    (hk : k*d = a*d-b*c) (hk' : 0 < k) (hp : p ∈ unit) (hq : q ∈ unit) :
    Integrable (density p q a b c d) samples ∧
    (∫ z, density p q a b c d z ∂samples) =
      double p q (fun x y => logCost (plane a b c d x y)) := by
  have hh (n : ℕ) : ∀ x ∈ unit, ∀ y ∈ unit, 0 < plane (a+k*pad n) b c d x y := by
    intro x hx y hy
    have hu := h _ hx _ hy
    unfold plane at hu ⊢
    linarith only [hu,mul_pos hk' (pad_pos n)]
  have he (n : ℕ) := smooth (hh n) hp hq
  apply limit (f := lifted p q a b c d k) (fun n => (he n).1.div_const _)
  · intro n
    filter_upwards [ae_samples] with z hz
    rw [lifted_eq hk]
    have h₁ := (range hp (Ioc_subset_Icc_self hz.1)).1
    have h₂ := (range hq (Ioc_subset_Icc_self hz.2)).1
    have h₃ := hi _ hz.1 _ hz.2
    have := pad_pos n
    positivity
  · filter_upwards [ae_samples] with z hz
    intro n m hnm
    simp only [lifted_eq hk]
    have h₃ := hi _ hz.1 _ hz.2
    have := pad_pos m
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (add_le_add_right
          (mul_le_mul_of_nonneg_left (pad_anti hnm) hk'.le) _) _))
      (range hq (Ioc_subset_Icc_self hz.2)).1) (range hp (Ioc_subset_Icc_self hz.1)).1
  · filter_upwards [ae_samples] with z hz
    have h₃ := hi _ hz.1 _ hz.2
    simp only [lifted_eq hk,density,bend]
    have ht : Tendsto (fun n => plane a b c d z.1 z.2+k*pad n) atTop
        (𝓝 (plane a b c d z.1 z.2)) := by
      simpa using (pad_zero.const_mul k).const_add (plane a b c d z.1 z.2)
    exact tendsto_const_nhds.mul (tendsto_const_nhds.mul
      (tendsto_const_nhds.div (ht.pow 3) (by positivity)))
  have ht : ContinuousAt (fun t : ℝ => double p q (fun x y => logCost (plane (a+k*t) b c d x y)) /
      (1+t)^2) 0 := by
    have hc : Continuous logCost := continuous_mul_log
    unfold double gap plane
    fun_prop (disch := norm_num)
  simp only [lifted,integral_div,fun n => (he n).2]
  simpa [Function.comp_def] using (ht.tendsto.comp pad_zero)
end Response.SAT.Green
