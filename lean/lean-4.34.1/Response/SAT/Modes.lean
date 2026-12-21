module

public import Response.SAT.Chord
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section
open Real Set
noncomputable section
namespace Response.SAT.Reflection

theorem exp_support (x s t : ℝ) : (1+(s-t)*x)*exp (t*x) ≤ exp (s*x) := by
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((s-t)*x)) (exp_pos (t*x)).le
  rwa [add_comm _ 1,← exp_add,show (s-t)*x+t*x=s*x by ring] at hh

theorem mode_bound {x t : ℝ} (ht : t ∈ unit) : exp (t*x) ≤ 1+exp x := by
  rcases le_total 0 x with hx|hx
  · exact (exp_le_exp.mpr (mul_le_of_le_one_left hx ht.2)).trans
      (le_add_of_nonneg_left zero_le_one)
  exact (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht.1 hx)).trans
    (le_add_of_nonneg_right (exp_pos _).le)

theorem mode_slope {s t δ : ℝ} (h : s ≤ t) (hs : δ ≤ s) (ht : t ≤ 1-δ)
    (hd : 0 < δ) (x : ℝ) : |exp (s*x)-exp (t*x)| ≤ ((t-s)/δ)*(1+exp x) := by
  have hu := exp_support x s t
  have hv := exp_support x t s
  rw [abs_le]
  constructor
  · have hh := exp_support x (t+δ) t
    have hz := mode_bound (x := x) (t := t+δ) ⟨by linarith, by linarith⟩
    have hp : δ*(x*exp (t*x)) ≤ 1+exp x := by linarith [exp_pos (t*x)]
    have he := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr h)
    rw [div_mul_eq_mul_div,← neg_div,div_le_iff₀ hd]
    linarith only [he,mul_le_mul_of_nonneg_left hu hd.le]
  have hh := exp_support x (s-δ) s
  have hz := mode_bound (x := x) (t := s-δ) ⟨by linarith, by linarith⟩
  have hp : -(δ*(x*exp (s*x))) ≤ 1+exp x := by linarith [exp_pos (s*x)]
  have he := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr h)
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith only [he,mul_le_mul_of_nonneg_left hv hd.le]

variable {ι : Type}
structure Modes (ι : Type) where
  m : ℕ
  x : Fin m → ℝ
  w : Fin m → ι → ℝ

namespace Modes

def value (p : Modes ι) (t : ℝ) (a b : ι) :=
  ∑ l, exp (t*p.x l)*(p.w l a*p.w l b)

theorem cont (p : Modes ι) (a b : ι) : Continuous (fun t => p.value t a b) := by
  unfold value; fun_prop

def size (p : Modes ι) (a : ι) := p.value 0 a a + p.value 1 a a

theorem total (p : Modes ι) (a b : ι) :
    ∑ l, (1+exp (p.x l))*|p.w l a*p.w l b| ≤ p.size a+p.size b := by
  have h (x y : ℝ) : |x*y| ≤ x*x+y*y := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x-y),sq_nonneg (x+y)]
  simp only [size,value,zero_mul,exp_zero,one_mul,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l _
  apply (mul_le_mul_of_nonneg_left (h _ _) (by positivity : 0 ≤ 1+exp (p.x l))).trans
  exact le_of_eq (by ring)

theorem bound (p : Modes ι) (a b : ι) {t : ℝ} (ht : t ∈ unit) :
    |p.value t a b| ≤ p.size a+p.size b := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (p.total a b)
  apply Finset.sum_le_sum
  intro l _
  rw [abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right (mode_bound ht) (abs_nonneg _)

theorem slope (p : Modes ι) (a b : ι) {s t δ : ℝ} (h : s ≤ t) (hs : δ ≤ s)
    (ht : t ≤ 1-δ) (hd : 0 < δ) :
    |p.value s a b-p.value t a b| ≤ ((t-s)/δ)*(p.size a+p.size b) := by
  unfold value
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (p.total a b) (div_nonneg (sub_nonneg.mpr h) hd.le))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  rw [← sub_mul,abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mode_slope h hs ht hd _) (abs_nonneg _)

end Modes
end Response.SAT.Reflection
