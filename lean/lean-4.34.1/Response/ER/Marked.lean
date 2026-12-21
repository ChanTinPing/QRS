module

public import Response.ER.Affinity
@[expose] public section
open Finset Real
noncomputable section
namespace Response.ER.Channel
variable {k : ℕ}
def read (ps : List (Letter k)) (a : Fin k) := √(X ps a * (Z ps - X ps a))

theorem split_sum (I : Finset (Fin k)) (f : Fin k → ℝ) (h : ∀ i, 0 ≤ f i) :
    √(∑ i ∈ I, f i) ≤ ∑ i ∈ I, √(f i) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (subadd (h i) (sum_nonneg fun j _ => h j)).trans (by gcongr)

theorem mark (ps : List (Letter k)) (a : Fin k) :
    read ps a ≤ ∑ b ∈ univ.erase a, cross ps a b := by
  unfold read
  apply le_trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (rest ps a) (X_nn ps a)))
  rw [mul_sum]
  apply (split_sum _ _ (fun b => mul_nonneg (X_nn ps a) (A_nn ps b))).trans
  apply sum_le_sum
  intro b hb
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
    (X_C ps a b (mem_erase.mp hb).1) (A_nn ps b))

theorem cancel (ps : List (Letter k)) (a : Fin k) :
    Z ps * √((X ps a / Z ps)*(1-X ps a / Z ps)) = read ps a := by
  have hn := X_nn ps a
  have hu := X_le ps a
  rcases (hn.trans hu).eq_or_lt with he|hp
  · have : X ps a = 0 := by linarith
    simp [read,this]
  conv_lhs => lhs; rw [← Real.sqrt_sq hp.le]
  rw [← Real.sqrt_mul (sq_nonneg _)]
  unfold read
  congr 1
  field_simp
end Response.ER.Channel
