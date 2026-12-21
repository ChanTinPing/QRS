module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Add
@[expose] public section
open Real Set
noncomputable section
namespace Response.Zigzag
variable {f g : ℝ → ℝ} {K L : ℝ}

theorem deriv_bound (h : ∀ x, HasDerivAt f (g x) x) (hk : ∀ x, |g x| ≤ K) (x y : ℝ) :
    |f x - f y| ≤ K * |x-y| := by
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := g) (C := K) (fun z _ => (h z).hasDerivWithinAt)
      (fun z _ => by simpa only [Real.norm_eq_abs] using hk z) (mem_univ y) (mem_univ x)

theorem rectangle (h : ∀ x, HasDerivAt f (g x) x)
    (hl : ∀ x y, |g x - g y| ≤ L * |x-y|) (u a b : ℝ) :
    |(f (u+b+a) - f (u+b)) - (f (u+a) - f u)| ≤ L * |a| * |b| := by
  let F (x : ℝ) := f (x+a) - f x
  have h1 (x) : HasDerivAt F (g (x+a) - g x) x := by
    simpa only [F,Function.comp_def,mul_one,id_eq,Pi.sub_def] using
      ((h (x+a)).comp x ((hasDerivAt_id' x).add_const a)).sub (h x)
  have h2 (x : ℝ) : |g (x+a) - g x| ≤ L * |a| := by
    simpa using hl (x+a) x
  simpa only [F,add_sub_cancel_left] using deriv_bound h1 h2 (u+b) u

theorem smooth (h : ∀ x, HasDerivAt f (g x) x) (hk : ∀ x, |g x| ≤ K)
    (hl : ∀ x y, |g x - g y| ≤ L * |x-y|) (u a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ a+b-c ∧ a+b-c ≤ a*b) :
    |(f (u+c) - f (u+b)) - (f (u+a) - f u)| ≤ (K+L) * a * b := by
  have hk0 : 0 ≤ K := (abs_nonneg _).trans (hk 0)
  have ha' := rectangle h hl u a b
  rw [abs_of_nonneg ha,abs_of_nonneg hb] at ha'
  have he := deriv_bound h hk (u+b+a) (u+c)
  rw [show u+b+a-(u+c) = a+b-c by ring,abs_of_nonneg hc.1] at he
  have hf := he.trans (mul_le_mul_of_nonneg_left hc.2 hk0)
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp ha').1,(abs_le.mp ha').2,
    (abs_le.mp hf).1,(abs_le.mp hf).2]
end Response.Zigzag
