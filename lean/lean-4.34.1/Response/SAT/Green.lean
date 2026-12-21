module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section
open MeasureTheory Set intervalIntegral
noncomputable section
namespace Response.SAT.Green

abbrev unit := Icc (0:ℝ) 1
def kernel (p x : ℝ) := min ((1-p)*x) (p*(1-x))
def gap (p : ℝ) (f : ℝ → ℝ) := (1-p)*f 0+p*f 1-f p

theorem range {p x : ℝ} (hp : p ∈ unit) (hx : x ∈ unit) :
    kernel p x ∈ Icc 0 x := by
  refine ⟨le_min (mul_nonneg (sub_nonneg.mpr hp.2) hx.1)
    (mul_nonneg hp.1 (sub_nonneg.mpr hx.2)),?_⟩
  exact (min_le_left _ _).trans (mul_le_of_le_one_left hx.1 (sub_le_self _ hp.1))

structure Two (f g h : ℝ → ℝ) : Prop where
  first : ∀ x ∈ unit, HasDerivAt f (g x) x
  second : ∀ x ∈ unit, HasDerivAt g (h x) x
  cont : ContinuousOn h unit

variable {f g h : ℝ → ℝ}

theorem Two.linear (he : Two f g h) (s r : ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ 1) (hab : a ≤ b) :
    (∫ x in a..b, (s*x+r)*h x) =
    ((s*b+r)*g b-s*f b)-((s*a+r)*g a-s*f a) := by
  have hc : ContinuousOn f unit := fun x hx => (he.first x hx).continuousAt.continuousWithinAt
  have hd : ContinuousOn g unit := fun x hx => (he.second x hx).continuousAt.continuousWithinAt
  have ht : Icc a b ⊆ unit := Icc_subset_Icc ha hb
  refine integral_eq_sub_of_hasDerivAt_of_le hab
    (f := fun x => (s*x+r)*g x-s*f x)
    ((((continuousOn_const.mul continuousOn_id).add continuousOn_const).mul
      (hd.mono ht)).sub (continuousOn_const.mul (hc.mono ht))) ?_
    ((((continuousOn_const.mul continuousOn_id).add continuousOn_const).mul
      (he.cont.mono ht)).intervalIntegrable_of_Icc hab)
  intro x hx
  have hu := ht (Ioo_subset_Icc_self hx)
  convert ((((hasDerivAt_id' x).const_mul s).add_const r).mul
    (he.second x hu)).sub ((he.first x hu).const_mul s) using 1
  ring

theorem Two.formula (he : Two f g h) {p : ℝ} (hp : p ∈ unit) :
    (∫ x in (0:ℝ)..1, kernel p x*h x) = gap p f := by
  have hi : ContinuousOn (fun x => kernel p x*h x) unit :=
    (show Continuous (kernel p) by unfold kernel; fun_prop).continuousOn.mul he.cont
  rw [← integral_add_adjacent_intervals
    ((hi.mono (Icc_subset_Icc le_rfl hp.2)).intervalIntegrable_of_Icc hp.1)
    ((hi.mono (Icc_subset_Icc hp.1 le_rfl)).intervalIntegrable_of_Icc hp.2)]
  have h₁ : (∫ x in (0:ℝ)..p, kernel p x*h x) =
      ∫ x in (0:ℝ)..p, ((1-p)*x+0)*h x := by
    refine integral_congr (fun x hx => ?_)
    rw [uIcc_of_le hp.1] at hx
    rw [kernel,min_eq_left (by linarith [hx.2]),add_zero]
  have h₂ : (∫ x in p..(1:ℝ), kernel p x*h x) =
      ∫ x in p..(1:ℝ), (-p*x+p)*h x := by
    refine integral_congr (fun x hx => ?_)
    rw [uIcc_of_le hp.2] at hx
    rw [kernel,min_eq_right (by linarith [hx.1])]
    ring
  rw [h₁,h₂,he.linear _ _ le_rfl hp.2 hp.1,he.linear _ _ hp.1 le_rfl hp.2,gap]
  ring

theorem Two.sample (he : Two f g h) {p : ℝ} (hp : p ∈ unit) :
    (∫ u in (0:ℝ)..1, kernel p (u^2)*h (u^2)*(2*u)) = gap p f := by
  have hf (u : ℝ) (_ : u ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun x : ℝ => x^2) (2*u) u := by simpa using hasDerivAt_pow 2 u
  have hi : ContinuousOn (fun x => kernel p x*h x) unit :=
    (show Continuous (kernel p) by unfold kernel; fun_prop).continuousOn.mul he.cont
  have hm : (fun x : ℝ => x^2) '' uIcc 0 1 ⊆ unit := by
    rw [uIcc_of_le zero_le_one]
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨sq_nonneg _,pow_le_one₀ hx.1 hx.2⟩
  have hx := integral_comp_mul_deriv' hf (by fun_prop) (hi.mono hm)
  simpa only [Function.comp_apply,zero_pow (by decide : 2 ≠ 0),one_pow] using hx.trans
    (by simpa using he.formula hp : (∫ x in (0:ℝ)^2..(1:ℝ)^2, kernel p x*h x) = gap p f)
end Response.SAT.Green
