module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
@[expose] public section

noncomputable section
open Finset Set
namespace Response.Cube

theorem sibling_gate {s t a p : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hp : p ≤ 1) (ha : s*p ≤ a) :
    a + (t-s)*p ≤ (1+t)/(1+s)*(1+a) := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hp ha) (sub_nonneg.mpr hst),hs]

/-- Ordered simplex integral in the path estimate, recursive in depth. -/
def ordered (F : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, t => ∫ s in (0:ℝ)..t, F s * ordered F n s

def primitive (a : ℝ → ℝ) (s : ℝ) := ((1+a s)^3-1)/3
def density (a P : ℝ → ℝ) (s : ℝ) := P s * (1+a s)^2

theorem primitive_deriv {a P : ℝ → ℝ} {s : ℝ} (h : HasDerivAt a (P s) s) :
    HasDerivAt (primitive a) (density a P s) s := by
  convert (((h.const_add 1).pow 3).sub_const 1).div_const 3 using 1
  · rfl
  unfold density
  norm_num
  ring

theorem ordered_eq {T : ℝ} (hT : 0 ≤ T) {a P : ℝ → ℝ}
    (ha : a 0 = 0) (hp : ContinuousOn P (Icc 0 T))
    (hd : ∀ s ∈ Icc 0 T, HasDerivAt a (P s) s) (n : ℕ) :
    ordered (density a P) n T = primitive a T ^ n / n.factorial := by
  induction n generalizing T with
  | zero => simp [ordered]
  | succ n ih =>
    let F := density a P
    let A := primitive a
    have hc : ContinuousOn a (Icc 0 T) := fun s hs => (hd s hs).continuousAt.continuousWithinAt
    have hf : ContinuousOn F (Icc 0 T) := hp.mul ((continuousOn_const.add hc).pow _)
    have hA : ContinuousOn A (Icc 0 T) :=
      fun s hs => (primitive_deriv (hd s hs)).continuousAt.continuousWithinAt
    have aux : ∀ s ∈ uIcc 0 T,
        HasDerivAt (fun x => A x ^ (n+1) / (n+1).factorial)
          (F s * (A s ^ n / n.factorial)) s := by
      rw [uIcc_of_le hT]
      intro s hs
      have h : HasDerivAt A (F s) s := primitive_deriv (hd s hs)
      convert (h.pow (n+1)).div_const (↑(n+1).factorial : ℝ) using 1
      rw [Nat.factorial_succ,Nat.add_sub_cancel]
      push_cast
      field_simp
    have hi : IntervalIntegrable (fun s => F s * (A s ^ n / n.factorial))
        MeasureTheory.volume 0 T :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hT]
        exact hf.mul ((hA.pow n).div_const _))
    rw [ordered]
    calc
      _ = ∫ s in (0:ℝ)..T, F s * (A s ^ n / n.factorial) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hT]
        intro s hs
        have sub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
        exact congrArg (F s * ·) (ih hs.1 (hp.mono sub) (fun x hx => hd x (sub hx)))
      _ = _ := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt aux hi]
        simp [A,primitive,ha]

/-- Once a fixed path has the integrated bound of §2, summing over
at most (3 D)^n labelled paths produces a polynomial in T.
The estimate is uniform in the truncation depth m. -/
theorem polynomial_sum {T D : ℝ} (hT : 0 ≤ T) (hD : 0 < D) {a P : ℝ → ℝ}
    (ha : a 0 = 0) (hp : ContinuousOn P (Icc 0 T))
    (hd : ∀ s ∈ Icc 0 T, HasDerivAt a (P s) s) (K m : ℕ)
    (hl : 0 ≤ primitive a T) (hk : 18 * primitive a T ≤ K * Real.log (2+T)) :
    (∑ n ∈ Finset.range m, (3*D)^n * ((1+T)^2 / D^n * 6^n * ordered (density a P) n T))
    ≤ (1+T)^2 * (2+T)^K := by
  calc
    _ = (1+T)^2 * ∑ n ∈ Finset.range m, (18*primitive a T)^n / n.factorial := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [ordered_eq hT ha hp hd, mul_pow 3 D, mul_pow 18, show (18:ℝ) = 3*6 by norm_num,
        mul_pow 3 6]
      field_simp
    _ ≤ (1+T)^2 * Real.exp (K * Real.log (2+T)) :=
      mul_le_mul_of_nonneg_left ((Real.sum_le_exp_of_nonneg (by positivity) m).trans
        (Real.exp_le_exp.mpr hk)) (sq_nonneg _)
    _ = _ := by rw [Real.exp_natCast_mul,Real.exp_log (by positivity)]

end Response.Cube
