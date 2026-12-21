module

public import Response.SAT.Maximum
public import Mathlib.Tactic.FieldSimp
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Shape

theorem step (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ ((n:ℝ)+1)*x^(n+2) - (n+2)*x^(n+1) + 1 := by
  induction n with
  | zero => norm_num; nlinarith [sq_nonneg (x-1)]
  | succ n ih =>
    push_cast
    have hh := mul_nonneg (mul_nonneg (show 0 ≤ (n:ℝ)+2 by positivity)
      (pow_nonneg hx (n+1))) (sq_nonneg (x-1))
    simp only [pow_succ] at hh ih ⊢
    linarith only [hh,ih]

theorem powers {x : ℝ} (hx : 0 ≤ x) :
    Monotone (fun i : ℕ => (x^(i+1)-1)/((i:ℝ)+1)) := by
  apply monotone_nat_of_le_succ
  intro i
  simp only [Nat.cast_add,Nat.cast_one]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [step x hx i]

def deficit (μ : ChannelLaw) (t n : ℕ) := 1 - mixed μ (n+2) t / mixed μ 1 t

variable {μ : ChannelLaw} {t : ℕ}

theorem integrable (μ : ChannelLaw) (s t : ℕ) : Integrable (mono s t) μ.toMeasure :=
  (show Continuous (mono s t) by unfold mono; fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem mixed_anti (μ : ChannelLaw) (t : ℕ) :
    Antitone (fun s => mixed μ s t) := by
  intro a b hab
  refine integral_mono (integrable μ b t) (integrable μ a t) (fun z => ?_)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one z.2.property.1 z.2.property.2 hab) (pow_nonneg z.1.property.1 _)

theorem mono_deficit (hc : 0 < mixed μ 1 t) : Monotone (deficit μ t) :=
  fun _ _ h => sub_le_sub_left (div_le_div_of_nonneg_right
    (mixed_anti μ t (Nat.add_le_add_right h 2)) hc.le) _

theorem nn_deficit (hc : 0 < mixed μ 1 t) (i : ℕ) : 0 ≤ deficit μ t i :=
  sub_nonneg.mpr ((div_le_one hc).mpr (mixed_anti μ t (by omega : 1 ≤ i+2)))

theorem secants (hc : 0 < mixed μ 1 t) (p : ℝ) (hp : 0 < p) :
    Monotone (fun i : ℕ => ((1-deficit μ t i)/p^(i+1)-1)/((i:ℝ)+1)) := by
  let f (i : ℕ) (z : Input) :=
    mono 1 t z * (((z.2.val / p)^(i+1)-1)/((i:ℝ)+1))
  have hi (i : ℕ) : Integrable (f i) μ.toMeasure :=
    (show Continuous (f i) by unfold f mono; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (i : ℕ) : ((1-deficit μ t i)/p^(i+1)-1)/((i:ℝ)+1) =
      (∫ z, f i z ∂μ.toMeasure) / mixed μ 1 t := by
    have h (z : Input) : f i z =
        (mono (i+2) t z / p^(i+1) - mono 1 t z)/((i:ℝ)+1) := by
      unfold f mono
      rw [div_pow,pow_succ _ (i+1)]
      ring
    simp only [h,integral_div,integral_sub ((integrable μ _ t).div_const _) (integrable μ 1 t)]
    unfold deficit
    change _ = (mixed μ (i+2) t / p^(i+1) - mixed μ 1 t) / _ / _
    field_simp
    ring
  intro i j hij
  simp only [he]
  refine div_le_div_of_nonneg_right (integral_mono (hi i) (hi j) (fun z => ?_)) hc.le
  exact mul_le_mul_of_nonneg_left (powers (div_nonneg z.2.property.1 hp.le) hij)
    (mul_nonneg (pow_nonneg z.2.property.1 _) (pow_nonneg z.1.property.1 _))
end Response.SAT.Shape
