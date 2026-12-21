module

public import Response.Regular.LocalLimit
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {A : Type*} [Fintype A] [DecidableEq A] {d : ℕ}

def hits (a : A) (x : Fin d → A) := ∑ i, if x i = a then (1:ℝ) else 0

theorem hit_moment {w : A → ℝ} (pos : ∀ a, 0 ≤ w a) (unit : ∑ a, w a = 1) (a : A) :
    (∑ x : Fin d → A, wordMass w x * exp (hits a x)) ≤ exp (d*(2*w a)) := by
  let f := fun b => w b * exp (if b = a then 1 else 0)
  have m : (∑ b, f b) ≤ exp (2*w a) := by
    have e (b) : f b = w b + if b = a then w a * (exp 1 - 1) else 0 := by
      by_cases h : b = a
      · simp [h,f]; ring
      · simp [h,f]
    simp_rw [e]
    rw [Finset.sum_add_distrib,unit]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    linarith only [add_one_le_exp (2*w a),mul_le_mul_of_nonneg_left exp_one_lt_three.le (pos a)]
  have r : (∑ x : Fin d → A, wordMass w x * exp (hits a x)) = (∑ b, f b)^d := by
    have g := Fintype.prod_sum (fun (_ : Fin d) a => f a)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at g
    rw [g]
    exact Finset.sum_congr rfl fun x _ => by
      unfold hits wordMass
      rw [exp_sum,← Finset.prod_mul_distrib]
  rw [r,exp_natCast_mul]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun b _ => mul_nonneg (pos b) (exp_pos _).le) m d

variable {C : Type*} [Fintype C] [DecidableEq C]

theorem good_hit_moment {p : ℝ} (hp : 0 ≤ p) (small : Fintype.card C*p ≤ 1)
    (hz : 0 < Z p (Fintype.card C) d) (a : Option C) :
    (∑ x : GoodWord C d, starLaw p x.val * exp (hits a x.val)) ≤
    exp (d*(2*plantedLetter C p a)) / Z p (Fintype.card C) d := by
  have pos (i) : 0 ≤ plantedLetter C p i := by
    cases i
    · exact sub_nonneg.mpr small
    · exact hp
  rw [good_sum p (fun x => exp (hits a x)),le_div_iff₀ hz,Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) (hit_moment pos (letter_unit p) a)
  rw [mul_right_comm,starLaw,div_mul_cancel₀ _ hz.ne']
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  split
  · exact le_rfl
  · exact Finset.prod_nonneg fun i _ => pos _

end Response.Regular
