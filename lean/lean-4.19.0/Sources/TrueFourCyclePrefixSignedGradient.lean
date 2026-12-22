module

public import TrueFourCycleMarginalEndpoint
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def signedSquare (W : V → V → ℝ) (u v : V) := ∑ a, W u a * W a v

def signedGradient (W : V → V → ℝ) (u v : V) :=
  ∑ a, ∑ b, if a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧ a ≠ b then
    W u a * W a b * W b v else 0

theorem signedGradient_formula (W : V → V → ℝ) (u v : V)
    (hd : ∀ a, W a a = 0) :
    signedGradient W u v =
      (∑ a, W u a * signedSquare W a v) -
       W u v * (signedSquare W u u + signedSquare W v v - W v u * W u v) := by
  classical
  let f := fun (a b : V) => W u a * W a b * W b v
  have h (a b : V) :
      (if a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧ a ≠ b then f a b else 0) =
      f a b - (if a = v then f a b else 0) - (if b = u then f a b else 0) +
        (if a = v ∧ b = u then f a b else 0) := by
    by_cases ha : a = v <;> by_cases hb : b = u
    · simp [ha,hb]
    · simp [ha,hb]
    · simp [ha,hb]
    · rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right (fun c : a = v ∧ b = u => ha c.1)]
      by_cases h1 : a = u
      · simp [f,h1,hd]
      by_cases h2 : b = v
      · simp [f,h2,hd]
      by_cases h3 : a = b
      · simp [f,h3,hd]
      simp [ha,hb,h1,h2,h3]
  unfold signedGradient
  change (∑ a, ∑ b, if a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧ a ≠ b then f a b else 0) = _
  simp_rw [h, sum_add_distrib, sum_sub_distrib]
  have h1 : (∑ a, ∑ b, f a b) = ∑ a, W u a * signedSquare W a v := by
    simp only [f,signedSquare,mul_sum,mul_assoc]
  have h2 : (∑ a, ∑ b, if a = v then f a b else 0) =
      W u v * signedSquare W v v := by
    have hrow (a : V) : (∑ b, if a = v then f a b else 0) =
        if a = v then ∑ b, f a b else 0 := by
      by_cases ha : a = v <;> simp [ha]
    simp_rw [hrow]
    simp [f,signedSquare,mul_sum,mul_assoc]
  have h3 : (∑ a, ∑ b, if b = u then f a b else 0) =
      W u v * signedSquare W u u := by
    simp only [sum_ite_eq', mem_univ, ite_true, signedSquare, mul_sum]
    apply sum_congr rfl
    intro a _
    dsimp [f]
    ring
  have h4 : (∑ a, ∑ b, if a = v ∧ b = u then f a b else 0) =
      W u v * (W v u * W u v) := by
    have hrow (a : V) : (∑ b, if a = v ∧ b = u then f a b else 0) =
        if a = v then f a u else 0 := by
      by_cases ha : a = v <;> simp [ha]
    simp_rw [hrow]
    simp [f,mul_assoc]
  rw [h1,h2,h3,h4]
  ring

theorem signedGradient_bound (W : V → V → ℝ) (u v : V)
    {B D Q L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hd : ∀ a, W a a = 0) (hEntry : ∀ a b, |W a b| ≤ B)
    (hRow : ∑ a, |W u a| ≤ D)
    (hDiag : ∀ a, |signedSquare W a a| ≤ Q)
    (hOff : ∀ a ≠ v, |signedSquare W a v| ≤ L) :
    |signedGradient W u v| ≤ D * L + B * (3 * Q + B ^ 2) := by
  classical
  have hCub : |∑ a, W u a * signedSquare W a v| ≤ D * L + B * Q := by
    calc
      _ ≤ ∑ a, |W u a * signedSquare W a v| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, (|W u a| * L + if a = v then B * Q else 0) := by
        apply sum_le_sum
        intro a _
        rw [abs_mul]
        by_cases ha : a = v
        · subst a
          rw [ite_eq_left rfl]
          have H := mul_le_mul (hEntry u v) (hDiag v) (abs_nonneg _) hB
          linarith [mul_nonneg (abs_nonneg (W u v)) hL]
        · rw [ite_eq_right ha,add_zero]
          exact mul_le_mul_of_nonneg_left (hOff a ha) (abs_nonneg _)
      _ ≤ _ := by
        rw [sum_add_distrib,← sum_mul]
        simpa using add_le_add_left (mul_le_mul_of_nonneg_right hRow hL) (B*Q)
  have hProd : |W v u * W u v| ≤ B^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul (hEntry v u) (hEntry u v) (abs_nonneg _) hB
  have hCorrection : |signedSquare W u u + signedSquare W v v - W v u * W u v| ≤
      2 * Q + B^2 := by
    have h := abs_sub (signedSquare W u u + signedSquare W v v) (W v u * W u v)
    have h' := abs_add_le (signedSquare W u u) (signedSquare W v v)
    linarith [hDiag u,hDiag v]
  rw [signedGradient_formula W u v hd]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  calc
    _ ≤ D*L+B*Q+B*(2*Q+B^2) := add_le_add hCub
      (mul_le_mul (hEntry u v) hCorrection (abs_nonneg _) hB)
    _ = _ := by ring

theorem signedGradient_scale (W : V → V → ℝ) (u v : V) (r : ℝ) :
    signedGradient (fun a b => r * W a b) u v = r ^ 3 * signedGradient W u v := by
  unfold signedGradient
  simp only [mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  split <;> ring

#print axioms signedGradient_bound
#print axioms signedGradient_scale
end
end JSP960.TrueFourCycle
