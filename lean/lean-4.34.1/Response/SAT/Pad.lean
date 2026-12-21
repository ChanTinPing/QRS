module

public import Response.SAT.Bend
public import Mathlib.Tactic.LinearCombination
public import Response.SAT.LiftLimit
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public section
open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
namespace Response.SAT.Green
open Observation
variable {a b c d p q k : ℝ}

def samples := (volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioc (0:ℝ) 1))
def density (p q a b c d : ℝ) (z : ℝ × ℝ) :=
  kernel p z.1*(kernel q z.2*bend a b c d z.1 z.2)

theorem ae_samples : ∀ᵐ z ∂samples, z.1 ∈ Ioc (0:ℝ) 1 ∧ z.2 ∈ Ioc (0:ℝ) 1 :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc))

theorem smooth (h : ∀ x ∈ unit, ∀ y ∈ unit, 0 < plane a b c d x y)
    (hp : p ∈ unit) (hq : q ∈ unit) :
    Integrable (density p q a b c d) samples ∧
    (∫ z, density p q a b c d z ∂samples) =
      double p q (fun x y => logCost (plane a b c d x y)) := by
  have hc : ContinuousOn (density p q a b c d) (unit ×ˢ unit) := by
    unfold density bend
    have hg (r : ℝ) : Continuous (kernel r) := by unfold kernel; fun_prop
    have hpw : Continuous (fun z : ℝ × ℝ => (plane a b c d z.1 z.2) ^ 3) := by
      unfold plane
      fun_prop
    have hnz (z : ℝ × ℝ) (hz : z ∈ unit ×ˢ unit) :
        (plane a b c d z.1 z.2) ^ 3 ≠ 0 :=
      pow_ne_zero 3 (h z.1 hz.1 z.2 hz.2).ne'
    exact (hg p |>.comp continuous_fst).continuousOn.mul
      ((hg q |>.comp continuous_snd).continuousOn.mul
        (continuousOn_const.div hpw.continuousOn hnz))
  have hi : Integrable (density p q a b c d) samples := by
    rw [samples,Measure.prod_restrict]
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  refine ⟨hi,?_⟩
  rw [samples,integral_prod _ hi,← double_eq h hp hq]
  simp only [density,integral_const_mul,intervalIntegral.integral_of_le zero_le_one]

def pad (n : ℕ) := 1/((n:ℝ)+1)
theorem pad_pos (n : ℕ) : 0 < pad n := by unfold pad; positivity
theorem pad_anti : Antitone pad :=
  fun i j h => one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr h) _)
theorem pad_zero : Tendsto pad atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def lifted (p q a b c d k : ℝ) (n : ℕ) (z : ℝ × ℝ) :=
  density p q (a+k*pad n) b c d z / (1+pad n)^2

theorem lifted_eq (hk : k*d = a*d-b*c) (n : ℕ) (z : ℝ × ℝ) :
    lifted p q a b c d k n z = kernel p z.1*(kernel q z.2*
      (2*(a*d-b*c)^2/(plane a b c d z.1 z.2+k*pad n)^3)) := by
  have hh : (a+k*pad n)*d-b*c=(a*d-b*c)*(1+pad n) := by
    linarith only [congrArg (fun r => r*pad n) hk]
  have ht : plane (a+k*pad n) b c d z.1 z.2 = plane a b c d z.1 z.2+k*pad n := by
    unfold plane; ring
  unfold lifted density bend
  rw [hh,ht,mul_pow]
  have h := pad_pos n
  have he : (1+pad n)^2 ≠ 0 := by positivity
  generalize plane a b c d z.1 z.2 + k*pad n = r
  simp only [div_eq_mul_inv]
  linear_combination
    kernel p z.1*(kernel q z.2* (2*(a*d-b*c)^2*(r^3)⁻¹)) * (mul_inv_cancel₀ he)
end Response.SAT.Green
