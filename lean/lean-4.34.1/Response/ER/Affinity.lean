module

public import Response.ER.AddLetter
public import Response.ER.Absence
@[expose] public section
open Finset Real
noncomputable section
namespace Response.ER.Channel
variable {k : ℕ}

theorem subadd {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √(x+y) ≤ √x + √y := by
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [sq_sqrt hx,sq_sqrt hy,mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)]⟩

def affinity (p : Letter k) (a b : Fin k) := √((1-p.p a)*(1-p.p b))
def error (p : Letter k) (b : Fin k) := √(p.p b*(1-p.p b))
def base (ps : List (Letter k)) (a b : Fin k) := √(A ps a * A ps b)
def cross (ps : List (Letter k)) (a b : Fin k) := √(C ps a b * A ps b)

variable (p : Letter k) (ps : List (Letter k)) (a b : Fin k)

theorem base_add : base (p::ps) a b = affinity p a b * base ps a b := by
  unfold base affinity
  rw [addA,addA,mul_mul_mul_comm,Real.sqrt_mul (mul_nonneg (sub_nonneg.mpr (p.le _))
    (sub_nonneg.mpr (p.le _)))]

theorem cross_add (hab : b ≠ a) : cross (p::ps) a b ≤
    affinity p a b * cross ps a b + error p b * base ps a b := by
  have ha := sub_nonneg.mpr (p.le a)
  have hb := sub_nonneg.mpr (p.le b)
  have h1 := A_nn ps a
  have h2 := A_nn ps b
  have h3 := C_nn ps a b
  have h4 := p.nn b
  unfold cross
  apply le_trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (addC p ps a b hab)
    (A_nn (p::ps) b)))
  rw [addA,add_mul]
  apply (subadd (by positivity) (by positivity)).trans_eq
  unfold affinity error base
  congr 1
  · rw [mul_mul_mul_comm,Real.sqrt_mul (mul_nonneg ha hb)]
  rw [mul_mul_mul_comm,Real.sqrt_mul (mul_nonneg h4 hb)]
end Response.ER.Channel
