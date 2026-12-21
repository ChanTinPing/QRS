module

public import Response.ER.Affinity
@[expose] public section
open Finset Real
noncomputable section
namespace Response.ER.Channel
variable {k : ℕ}
def loss (p : Letter k) (a : Fin k) := 1-√(1-p.p a)

theorem loss_le (p : Letter k) (a : Fin k) :
    0 ≤ loss p a ∧ loss p a ≤ p.p a := by
  have ha := sub_nonneg.mpr (p.le a)
  have hb := p.nn a
  have h := sq_sqrt ha
  have hn := sqrt_nonneg (1-p.p a)
  unfold loss
  constructor <;> nlinarith [mul_nonneg ha hb]

theorem loss_ge (p : Letter k) (a : Fin k) :
    50*p.p a^2 - 49.005*p.p a ≤ loss p a := by
  have h := sq_sqrt (sub_nonneg.mpr (p.le a))
  have h1 := mul_nonneg (p.nn a) (sq_nonneg (√(1-p.p a) - 0.01))
  have h2 := mul_nonneg (loss_le p a).1 (sqrt_nonneg (1-p.p a))
  have he : p.p a - loss p a = loss p a * √(1-p.p a) := by
    unfold loss; linarith
  have hh := mul_le_mul_of_nonneg_right (loss_le p a).2 (sqrt_nonneg (1-p.p a))
  linarith [congrArg (fun t => p.p a * t) h]

theorem f_max (p : Letter k) {a b : Fin k} (hab : b ≠ a) :
    affinity p a b ≤ 1 - (50*p.p a^2 - 49.005*p.p a) -
      (50*p.p b^2 - 49.005*p.p b) + (p.p a-p.p a^2) := by
  have hs : p.p a + p.p b ≤ 1 := by
    have h := (sum_le_sum_of_subset_of_nonneg (subset_univ {a,b})
      (fun i _ _ => p.nn i)).trans p.sub
    simpa [hab.symm] using h
  have hm := mul_le_mul (loss_le p a).2 ((loss_le p b).2.trans
    (show p.p b ≤ 1-p.p a by linarith)) (loss_le p b).1 (p.nn a)
  have he : affinity p a b = (1-loss p a)*(1-loss p b) := by
    rw [affinity,Real.sqrt_mul (sub_nonneg.mpr (p.le a))]
    simp [loss]
  linarith [loss_ge p a,loss_ge p b]
end Response.ER.Channel
