module

public import Response.SAT.MixedGreen
@[expose] public section
open MeasureTheory Real Set
noncomputable section
namespace Response.SAT.Green
open Observation
variable {a b c d p q : ℝ}

def Marks (p q a b c d : ℝ) :=
  Integrable (density p q a b c d) samples ∧
  (∫ z, density p q a b c d z ∂samples) =
    double p q (fun x y => logCost (plane a b c d x y))

theorem Marks.price (h : Marks p q a b c d) (w : ℝ) :
    (∫ z, density p q a b c d z / w ∂samples) =
      double p q (fun x y => logCost (plane a b c d x y / w)) := by
  rw [integral_div,h.2]
  simp only [div_eq_mul_inv,log_split _ w⁻¹,double,gap]
  unfold plane
  ring

theorem product (p q d : ℝ) : Marks p q 0 0 0 d := by
  have he (z : ℝ × ℝ) : density p q 0 0 0 d z = 0 := by simp [density,bend]
  constructor
  · have h : density p q 0 0 0 d = fun _ => 0 := funext he
    rw [h]
    exact integrable_zero _ _ _
  simp only [he,integral_zero,double,gap,plane,zero_mul,zero_add]
  simp only [log_split]
  ring

theorem opposite (ha : a ∈ unit) (hb : b ∈ unit) (hp : p ∈ unit) (hq : q ∈ unit) :
    Marks p q 0 a b (-(a*b)) := by
  have e (x y : ℝ) : plane 0 a b (-(a*b)) x y = a*x*(1-b*y)+b*y := by
    unfold plane; ring
  have hx := ha.1
  have hy := hb.1
  by_cases hv : a = 0 ∧ b = 0
  · rcases hv with ⟨rfl,rfl⟩
    exact product _ _ _
  apply mixed (k := 1) _ _ (by ring) one_pos hp hq
  · intro x h₁ y h₂
    rw [e]
    have hu := (mul_le_of_le_one_left h₂.1 hb.2).trans h₂.2
    exact add_nonneg (mul_nonneg (mul_nonneg hx h₁.1) (sub_nonneg.mpr hu))
      (mul_nonneg hy h₂.1)
  intro x h₁ y h₂
  rw [e]
  have hu := (mul_le_of_le_one_left h₂.1.le hb.2).trans h₂.2
  rcases hy.eq_or_lt with he|he
  · have hh : 0 < a := hx.lt_of_ne (by intro ht; exact hv ⟨ht.symm,he.symm⟩)
    rw [← he,zero_mul,sub_zero,mul_one,add_zero]
    exact mul_pos hh h₁.1
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg hx h₁.1.le) (sub_nonneg.mpr hu)) (mul_pos he h₂.1)

theorem same (ha : a ∈ unit) (hb : b ∈ unit) (hp : p ∈ unit) (hq : q ∈ unit) :
    Marks p q b 0 0 (a*(1-b)) := by
  rcases hb.1.eq_or_lt with he|he
  · rw [← he]
    exact product _ _ _
  have hx := ha.1
  have hy := sub_nonneg.mpr hb.2
  have e (x : ℝ) (h₁ : x ∈ unit) (y : ℝ) (h₂ : y ∈ unit) :
      0 < plane b 0 0 (a*(1-b)) x y := by
    have := h₁.1
    have := h₂.1
    unfold plane
    positivity
  exact mixed (fun x hx y hy => (e x hx y hy).le)
    (fun x hx y hy => e x (Ioc_subset_Icc_self hx) y (Ioc_subset_Icc_self hy))
    (k := b) (by ring) he hp hq
end Response.SAT.Green
#print axioms Response.SAT.Green.same
#print axioms Response.SAT.Green.opposite
