module

public import Response.ER.Moments
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
namespace Response.ER.Posterior
variable {G W : Type} [Fintype G] [Fintype W]

def marginal (p : G → W → ℝ) (g : G) := ∑ w, p g w
def joint (p : G → W → ℝ) (g : G) (x y : W) :=
  p g x * p g y / marginal p g
def sample (p : G → W → ℝ) (f : G → W → W → ℝ) :=
  ∑ g, ∑ x, ∑ y, joint p g x y * f g x y

omit [Fintype G] in
theorem total {p : G → W → ℝ} (hp : ∀ g w, 0 ≤ p g w) (g : G) (x : W) :
    ∑ y, joint p g x y = p g x := by
  have hm := sum_nonneg (s := univ) (fun w _ => hp g w)
  unfold joint
  simp only [div_eq_mul_inv,← sum_mul,← mul_sum]
  rw [← div_eq_mul_inv]
  rcases hm.eq_or_lt with h|h
  · have hz := (single_le_sum (s := univ) (f := p g) (fun i _ => hp g i)
      (mem_univ x)).trans h.ge
    rw [le_antisymm hz (hp g x)]
    simp
  exact mul_div_cancel_right₀ _ h.ne'

def submass (p : G → W → ℝ) (B : G → W → W → Prop) (g : G) :=
  ∑ x, ∑ y, if B g x y then joint p g x y else 0
def pairs (B : G → W → W → Prop) (g : G) : ℝ :=
  ∑ x, ∑ y, if B g x y then (1:ℝ) else 0

omit [Fintype G] in
theorem point {p : G → W → ℝ} {q : G → ℝ} {c : ℝ}
    (hp : ∀ g w, 0 ≤ p g w) (B : G → W → W → Prop)
    (h : ∀ g x y, B g x y → p g x ≤ q g*c ∧ p g y ≤ q g*c) (g : G) :
    submass p B g ^ 2 ≤ (q g*c)^2 * pairs B g := by
  have hm : 0 ≤ marginal p g := sum_nonneg fun w _ => hp g w
  have hj (x y) : 0 ≤ joint p g x y :=
    div_nonneg (mul_nonneg (hp g x) (hp g y)) hm
  have h1 : submass p B g ≤ marginal p g := by
    apply sum_le_sum
    intro x _
    rw [← total hp g x]
    exact sum_le_sum fun y _ => by split; exact le_rfl; exact hj x y
  have h0 : 0 ≤ submass p B g := by
    exact sum_nonneg fun x _ => sum_nonneg fun y _ => by split; exact hj x y; exact le_rfl
  rw [sq]
  apply (mul_le_mul_of_nonneg_right h1 h0).trans
  unfold submass pairs
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro y _
  split
  · rename_i hb
    rw [mul_one]
    rcases hm.eq_or_lt with he|he
    · rw [← he,zero_mul]; exact sq_nonneg _
    rw [joint,mul_div_cancel₀ _ he.ne',sq]
    exact mul_le_mul (h g x y hb).1 (h g x y hb).2 (hp g y) ((hp g x).trans (h g x y hb).1)
  simp
theorem transfer {p : G → W → ℝ} {q : G → ℝ} {c : ℝ}
    (hp : ∀ g w, 0 ≤ p g w) (hq : ∀ g, 0 ≤ q g) (ht : ∑ g, q g = 1)
    (B : G → W → W → Prop)
    (h : ∀ g x y, B g x y → p g x ≤ q g*c ∧ p g y ≤ q g*c) :
    (∑ g, submass p B g)^2 ≤ c^2 * ∑ g, q g * pairs B g := by
  have hn (g : G) : 0 ≤ pairs B g := by
    exact sum_nonneg fun x _ => sum_nonneg fun y _ => by split <;> norm_num
  have he (g : G) : submass p B g ≤ √(q g) * (√(q g) * √(c^2*pairs B g)) := by
    have hb := point hp B h g
    rw [← mul_assoc,Real.mul_self_sqrt (hq g)]
    apply le_trans (le_abs_self _)
    rw [← Real.sqrt_sq_eq_abs]
    apply (Real.sqrt_le_sqrt hb).trans_eq
    rw [mul_pow,mul_assoc,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (hq g)]
  have h0 : 0 ≤ ∑ g, submass p B g := by
    apply sum_nonneg
    intro g _
    apply sum_nonneg
    intro x _
    apply sum_nonneg
    intro y _
    split
    · exact div_nonneg (mul_nonneg (hp _ _) (hp _ _)) (sum_nonneg fun _ _ => hp _ _)
    exact le_rfl
  apply le_trans (pow_le_pow_left₀ h0 (sum_le_sum fun i _ => he i) 2)
  apply (sum_mul_sq_le_sq_mul_sq univ (fun g => √(q g))
    (fun g => √(q g)*√(c^2*pairs B g))).trans_eq
  simp only [mul_pow,sq_sqrt (hq _),sq_sqrt (mul_nonneg (sq_nonneg _) (hn _)),ht,one_mul]
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring
theorem weighted {p : G → W → ℝ} {q : G → ℝ} {c s t : ℝ}
    (hp : ∀ g w, 0 ≤ p g w) (hq : ∀ g, 0 ≤ q g) (ht : ∑ g, q g = 1)
    (B : G → W → W → Prop)
    (h : ∀ g x y, B g x y → p g x ≤ q g*c ∧ p g y ≤ q g*c)
    (hh : ∑ g, q g * pairs B g ≤ s)
    (hc : c^2*s ≤ t^2) (ht' : 0 ≤ t) :
    ∑ g, submass p B g ≤ t := by
  have hi := (transfer hp hq ht B h).trans ((mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans hc)
  nlinarith
end Response.ER.Posterior
