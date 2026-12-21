module

public import Response.Zigzag.Partition
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag
variable {I Ω : Type} [Fintype I] [Fintype Ω] {P : Palm I Ω} {w : Finset I → ℝ}
  {A B : Finset I} {r : ℝ}

theorem as_sum (w : Finset I → ℝ) (A : Finset I) :
    partition w A = ∑ T ∈ A.powerset, w T := by
  simp only [partition,term,← sum_filter]
  congr 1
  ext
  simp

theorem add_term (w : Finset I → ℝ) {i : I} (hi : i ∉ A) :
    partition w (insert i A) = partition w A + ∑ T ∈ A.powerset, w (insert i T) := by
  rw [as_sum,as_sum,sum_powerset_insert hi]

theorem trunc_log {z q a : ℝ} (hz : 0 < z) (ha : 0 ≤ a) (ha' : a ≤ z)
    (hq : z + a ≤ q) : a ≤ 2 * z * min 1 (log q - log z) := by
  have hx : 0 < z+a := by linarith
  have h1 := log_le_sub_one_of_pos (div_pos hz hx)
  rw [log_div hz.ne' hx.ne'] at h1
  have h2 := (le_div_iff₀ hx).mp (show log z - log (z+a) + 1 ≤ z / (z+a) by linarith)
  have h3 := log_le_log hz (show z ≤ z+a by linarith)
  have h4 := log_le_log hx hq
  rcases le_total 1 (log q - log z) with h|h
  · rw [min_eq_left h]; linarith
  rw [min_eq_right h]
  nlinarith [mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr h3),
    mul_le_mul_of_nonneg_left h4 hz.le]

theorem Packing.increment (h : Packing P w) {i : I} (hi : i ∉ A)
    (he : insert i A ⊆ B) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ok : Finset I → Prop) [DecidablePred ok] (hw : ∀ T ∈ A.powerset, ok T → r * w T ≤ w (insert i T)) :
    (∑ T ∈ A.powerset, if ok T then r * w T else 0) ≤
      2 * partition w A * min 1 (value w B - value w A) := by
  have ha : 0 ≤ ∑ T ∈ A.powerset, if ok T then r * w T else 0 := by
    apply sum_nonneg
    intro T _
    split
    · exact mul_nonneg hr (h.nn _)
    exact le_rfl
  apply trunc_log (h.positive _) ha
  · rw [as_sum]
    apply sum_le_sum
    intro T _
    split
    · exact mul_le_of_le_one_left (h.nn _) hr'
    exact h.nn _
  have hu : partition w (insert i A) ≤ partition w B := by
    rw [as_sum,as_sum]
    exact sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr he) fun _ _ _ => h.nn _
  rw [add_term w hi] at hu
  apply le_trans _ hu
  apply add_le_add le_rfl
  apply sum_le_sum
  intro T hT
  split
  · exact hw T hT ‹_›
  exact h.nn _
theorem Packing.gain (h : Packing P w) (B : I → Finset I) (L : Finset I → Finset I)
    (m : ℕ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hb : ∀ i, insert i A ⊆ B i)
    (hj : ∀ T i, i ∈ L T → i ∉ A)
    (hm : ∀ T ∈ A.powerset, w T ≠ 0 → m ≤ (L T).card)
    (hw : ∀ T ∈ A.powerset, ∀ i ∈ L T, r * w T ≤ w (insert i T)) :
    m * r / 2 ≤ ∑ i, min 1 (value w (B i) - value w A) := by
  have h1 (i : I) : (∑ T ∈ A.powerset, if i ∈ L T then r * w T else 0) ≤
      2 * partition w A * min 1 (value w (B i) - value w A) := by
    by_cases he : i ∈ A
    · have ht : ∀ T, i ∉ L T := fun T hi => hj T i hi he
      simp only [ht,ite_false,sum_const_zero]
      exact mul_nonneg (by have := h.positive A; positivity)
        (le_min zero_le_one (sub_nonneg.mpr (h.increasing ((subset_insert _ _).trans (hb i)))))
    exact h.increment he (hb i) hr hr' (fun T => i ∈ L T) (fun T hT => hw T hT i)
  have h2 (T : Finset I) (hT : T ∈ A.powerset) :
      m * r * w T ≤ ∑ i, if i ∈ L T then r * w T else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_assoc]
    by_cases ht : w T = 0
    · simp [ht]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm T hT ht)) (mul_nonneg hr (h.nn _))
  have hx := sum_le_sum (s := univ) fun i _ => h1 i
  rw [sum_comm,← mul_sum] at hx
  have hy := (sum_le_sum h2).trans hx
  rw [← mul_sum,← as_sum] at hy
  apply le_of_mul_le_mul_right _ (h.positive A)
  linarith
end Response.Zigzag

