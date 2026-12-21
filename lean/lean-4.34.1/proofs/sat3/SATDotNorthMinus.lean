module

public import SATDotNorthCalc
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.BigOperators.Field
@[expose] public section

/-! Bounds uniform in both finite truncations. Only the same
122 true-prior moments used by the eight windows enter the prices. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Minus
open Finset

def gap (v : ℕ → ℝ) (i : ℕ) := v i - v (i+1)

structure Decreasing (v : ℕ → ℝ) : Prop where
  nn : ∀ n, 0 ≤ v n
  anti : Antitone v
  convex : Antitone (gap v)

variable {v c : ℕ → ℝ}

lemma Decreasing.gap_nn (hv : Decreasing v) (n : ℕ) : 0 ≤ gap v n :=
  sub_nonneg.mpr (hv.anti (Nat.le_succ n))

lemma tel (hv : Decreasing v) (t : ℕ) {a b : ℕ} (hab : a ≤ b) :
    ∑ s ∈ Ico a b, gap v (s+t) ≤ v (a+t) := by
  have h : ∀ n, ∑ s ∈ range n, gap v (s+t) = v t - v (n+t) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,gap,show n.succ + t = n+t+1 by omega]
      ring
  rw [sum_Ico_eq_sub _ hab,h,h]
  linarith only [hv.nn (b+t)]

/-- Positive scalar upper envelope after removing the s−1 factor. -/
def unit (v : ℕ → ℝ) (s t : ℕ) :=
  min (0.41 * gap v (s+t)) (v (s+t) / (2.718 * (t+1:ℝ)))

def term (v c : ℕ → ℝ) (s t : ℕ) :=
  2 * c (t+1)^2 * unit v s t / s

def shortPrice (v : ℕ → ℝ) :=
  0.41^2 / 0.095 * ((∑ s ∈ Ico 98 400, ∑ t ∈ range 26, gap v (s+t)^2) +
    26 * gap v 400 * v 400)

def longPrice (v c : ℕ → ℝ) :=
  (∑ s ∈ Ico 2 200, ∑ t ∈ Ico 26 121, term v c s t) +
  (0.82 * v 200 / 200) * (∑ t ∈ Ico 26 121, c (t+1)^2) +
  0.82 * c 122^2 * ((∑ s ∈ Ico 2 200, v (s+121) / s) +
    (4.3 - ∑ j ∈ range 321, v j)/200)

lemma gap_tail (hv : Decreasing v) {a b : ℕ} (hab : a ≤ b) (t : ℕ) :
    ∑ s ∈ Ico a b, gap v (s+t)^2 ≤ gap v a * v a := by
  calc
    _ ≤ ∑ s ∈ Ico a b, gap v a * gap v (s+t) := by
      apply sum_le_sum
      intro s hs
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right
        (hv.convex ((mem_Ico.mp hs).1.trans (Nat.le_add_right s t))) (hv.gap_nn _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((tel hv t hab).trans (hv.anti (Nat.le_add_right a t))) (hv.gap_nn _)

theorem short (hv : Decreasing v) {M : ℕ} (hM : 400 ≤ M) :
    0.41^2 / 0.095 * (∑ s ∈ Ico 98 M, ∑ t ∈ range 26, gap v (s+t)^2) ≤
      shortPrice v := by
  unfold shortPrice
  rw [← sum_Ico_consecutive _ (by decide : 98 ≤ 400) hM]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add le_rfl
  rw [sum_comm]
  refine (sum_le_sum fun t _ => gap_tail hv hM t).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,mul_assoc]
  norm_num

lemma bound (v : ℕ → ℝ) (c : ℕ → ℝ) (s t : ℕ) :
    term v c s t ≤ 0.82 * c (t+1)^2 * gap v (s+t) / s := by
  unfold term unit
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ 2 * c (t+1)^2 * (0.41 * gap v (s+t)) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    _ = _ := by ring

lemma strip (hv : Decreasing v) (c : ℕ → ℝ) {M : ℕ} (hM : 200 ≤ M) (t : ℕ) :
    ∑ s ∈ Ico 200 M, term v c s t ≤ 0.82 * v 200 / 200 * c (t+1)^2 := by
  calc
    _ ≤ ∑ s ∈ Ico 200 M, (0.82 * c (t+1)^2 / 200) * gap v (s+t) := by
      apply sum_le_sum
      intro s hs
      refine (bound v c s t).trans ?_
      rw [div_mul_eq_mul_div]
      have hh : (200:ℝ) ≤ s := by exact_mod_cast (mem_Ico.mp hs).1
      exact div_le_div_of_nonneg_left
        (mul_nonneg (by positivity) (hv.gap_nn _)) (by norm_num) hh
    _ ≤ _ := by
      rw [← mul_sum]
      have h := (tel hv t hM).trans (hv.anti (Nat.le_add_right _ _))
      refine (mul_le_mul_of_nonneg_left h
        (show 0 ≤ 0.82 * c (t+1)^2 / 200 by positivity)).trans ?_
      exact le_of_eq (by ring)

lemma column (hv : Decreasing v) (hc : Antitone c) (hn : ∀ k, 0 ≤ c k)
    {N : ℕ} (hN : 121 ≤ N) (s : ℕ) :
    ∑ t ∈ Ico 121 N, term v c s t ≤ 0.82 * c 122^2 * (v (s+121) / s) := by
  calc
    _ ≤ ∑ t ∈ Ico 121 N, (0.82 * c 122^2 / s) * gap v (t+s) := by
      apply sum_le_sum
      intro t ht
      refine (bound v c s t).trans ?_
      have ht' : 121 ≤ t := (mem_Ico.mp ht).1
      rw [div_mul_eq_mul_div, Nat.add_comm t s]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (hv.gap_nn _)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact pow_le_pow_left₀ (hn _) (hc (by omega)) 2
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (tel hv s hN)
        (show 0 ≤ 0.82 * c 122^2 / s by positivity)).trans ?_
      rw [Nat.add_comm 121 s]
      exact le_of_eq (by ring)

lemma last (hv : Decreasing v) (hcap : ∀ n, ∑ k ∈ range n, v k ≤ 4.3)
    {M : ℕ} (hM : 200 ≤ M) :
    ∑ s ∈ Ico 200 M, v (s+121) / s ≤ (4.3 - ∑ j ∈ range 321, v j)/200 := by
  calc
    _ ≤ ∑ s ∈ Ico 200 M, v (s+121) / 200 := by
      apply sum_le_sum
      intro s hs
      have hh : (200:ℝ) ≤ s := by exact_mod_cast (mem_Ico.mp hs).1
      exact div_le_div_of_nonneg_left (hv.nn _) (by norm_num) hh
    _ ≤ _ := by
      rw [← sum_div,sum_Ico_add' v 200 M 121,sum_Ico_eq_sub _ (Nat.add_le_add_right hM 121)]
      exact div_le_div_of_nonneg_right (sub_le_sub (hcap _) le_rfl) (by norm_num)

theorem long (hv : Decreasing v) (hc : Antitone c) (hn : ∀ k, 0 ≤ c k)
    (hcap : ∀ n, ∑ k ∈ range n, v k ≤ 4.3) {M N : ℕ} (hM : 200 ≤ M) (hN : 121 ≤ N) :
    (∑ s ∈ Ico 2 M, ∑ t ∈ Ico 26 N, term v c s t) ≤ longPrice v c := by
  unfold longPrice
  simp_rw [← sum_Ico_consecutive _ (by decide : 26 ≤ 121) hN]
  rw [sum_add_distrib]
  apply add_le_add
  · rw [← sum_Ico_consecutive _ (by decide : 2 ≤ 200) hM]
    apply add_le_add le_rfl
    rw [sum_comm,mul_sum]
    exact sum_le_sum fun t _ => strip hv c hM t
  · refine (sum_le_sum fun s _ => column hv hc hn hN s).trans ?_
    rw [← mul_sum,← sum_Ico_consecutive _ (by decide : 2 ≤ 200) hM]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (last hv hcap hM)) (by positivity)

#print axioms short
#print axioms long
end Response.SATSign.Middle.NorthFinite.Minus
