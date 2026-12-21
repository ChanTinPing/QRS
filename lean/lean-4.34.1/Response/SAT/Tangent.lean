module

public import Response.SAT.Chord
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section
open MeasureTheory Real Set
noncomputable section
namespace Response.SAT.Reflection

def line (r k t : ℝ) := (r-t) * exp (k*t)
variable {H J D : ℝ → ℝ} {r k : ℝ}

theorem tilted_bound (hg : Gram H) (hH : ContinuousOn H unit)
    (hr : r ∈ Ioc (0:ℝ) 1) (k : ℝ) :
    ∃ B : ℝ, ∀ t ∈ unit,
      (r-t)*H t ≤ line r k t * H 0 + (line r k t * t)*B := by
  let h := fun t => exp (-k*t)*H t
  have hc : ContinuousOn h unit := by unfold h; fun_prop
  refine ⟨(h r - h 0)/r,?_⟩
  intro t ht
  have hh := mul_le_mul_of_nonneg_left ((hg.tilt k).weighted hc hr ht) (exp_pos (k*t)).le
  have he : exp (k*t)*exp (-k*t) = 1 := by rw [← exp_add]; ring_nf; simp
  have hz : exp (k*t) * ((r-t)*(exp (-k*t)*H t)) = (r-t)*H t := by
    linear_combination ((r-t)*H t)*he
  rw [hz] at hh
  apply hh.trans
  apply le_of_eq
  simp only [line,h,mul_zero,exp_zero,one_mul]
  ring

theorem integral_chord (hg : Gram H) (hH : ContinuousOn H unit)
    (hr : r ∈ Ioc (0:ℝ) 1) (hz : (∫ t in (0:ℝ)..1, line r k t * t) = 0) :
    (∫ t in (0:ℝ)..1, (r-t)*H t) ≤ (∫ t in (0:ℝ)..1, line r k t)*H 0 := by
  obtain ⟨B,hB⟩ := tilted_bound hg hH hr k
  have hi : IntervalIntegrable (fun t => (r-t)*H t) volume 0 1 :=
    (show ContinuousOn (fun t => (r-t)*H t) unit by fun_prop).intervalIntegrable_of_Icc zero_le_one
  have ha := (show Continuous (fun t => line r k t*H 0) by unfold line; fun_prop).intervalIntegrable
    (μ := volume) 0 1
  have hb := (show Continuous (fun t => (line r k t*t)*B) by unfold line; fun_prop).intervalIntegrable
    (μ := volume) 0 1
  have hh := intervalIntegral.integral_mono_on zero_le_one hi (ha.add hb) hB
  simp only [intervalIntegral.integral_add ha hb,intervalIntegral.integral_mul_const,
    hz,zero_mul,add_zero] at hh
  exact hh

theorem tangent (hg : Gram H) (hH : ContinuousOn H unit)
    (hr : r ∈ Ioc (0:ℝ) 1) (hz : (∫ t in (0:ℝ)..1, line r k t * t) = 0)
    (hJ : ContinuousOn J unit) (hD : ContinuousOn D unit)
    (h₁ : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt J (D t) t)
    (h₂ : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt D (H t) t) :
    J 1-J 0-D 0 ≤ (∫ t in (0:ℝ)..1, line r k t)*H 0 + (1-r)*(D 1-D 0) := by
  have hi : IntervalIntegrable (fun t => (r-t)*H t) volume 0 1 :=
    (show ContinuousOn (fun t => (r-t)*H t) unit by fun_prop).intervalIntegrable_of_Icc zero_le_one
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun x => J x + (r-x)*D x) ((r-t)*H t) t := by
    convert (h₁ t ht).add (((hasDerivAt_id' t).const_sub r).mul (h₂ t ht)) using 1
    ring
  have hc : ContinuousOn (fun x => J x + (r-x)*D x) unit := by fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd hi
  have hb := integral_chord hg hH hr hz
  rw [he] at hb
  linarith
end Response.SAT.Reflection
#print axioms Response.SAT.Reflection.tangent
