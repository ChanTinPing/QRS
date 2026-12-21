module

public import ChainBoundary
@[expose] public section

/-!
# Reweighting a finite-volume test after one edge is changed

A word stands for a product of spins at fixed integer sites. An edge tilt
reweights its expectation by two coefficients and a common normalizer
bounded below independently of the volume. All bounds are pointwise.
-/

namespace SpinReweight
open Real SpinChain ChainBoundary
noncomputable section

variable {L : ℕ}

def bit (z i : ℤ) (x : Spin L) : ℝ :=
  if z ≤ i then sign x (i-z).toNat else 1

def word (z : ℤ) (x : Spin L) (w : List ℤ) : ℝ := (w.map (fun i => bit z i x)).prod

def moment (β σ : ℝ) (z : ℤ) (d : Draw L) (outside : ℝ) (w : List ℤ) : ℝ :=
  Covariance.mean (law β σ (fun _ => outside) d) (fun x => word z x w)

def delta (β σ : ℝ) (z : ℤ) (d : Draw L) (w : List ℤ) :=
  moment β σ z d 1 w - moment β σ z d (-1) w

def A (r : ℝ) := (exp r + exp (-r)) / 2
def B (r : ℝ) := (exp r - exp (-r)) / 2

theorem bit_abs (z i : ℤ) (x : Spin L) : |bit z i x| = 1 := by
  unfold bit
  split
  · exact abs_sign _ _
  · exact abs_one

theorem word_abs (z : ℤ) (x : Spin L) (w : List ℤ) : |word z x w| = 1 := by
  induction w with
  | nil => simp [word]
  | cons i w ih =>
    change |bit z i x * word z x w| = 1
    rw [abs_mul, bit_abs, ih, one_mul]

theorem moment_abs (β σ : ℝ) (z : ℤ) (d : Draw L) (outside : ℝ) (w : List ℤ) :
    |moment β σ z d outside w| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, abs_of_nonneg (law_nonneg β σ _ d _), word_abs, mul_one, law_total]
  exact le_rfl

theorem positive (r : ℝ) : 0 < A r - |B r| := by
  rw [sub_pos, abs_lt]
  unfold A B
  constructor <;> linarith [exp_pos r, exp_pos (-r)]

theorem split_exp {x : ℝ} (hx : |x| = 1) (r : ℝ) : exp (r*x) = A r + B r * x := by
  unfold A B
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx
    rw [hx, mul_one]
    ring
  · rw [abs_of_nonpos h] at hx
    rw [show x = -1 by linarith, mul_neg_one]
    ring

private theorem reweighted {p f g : Spin L → ℝ} {β r : ℝ}
    (hp : ∀ x, 0 < p x) (z i j : ℤ) (w : List ℤ)
    (he : ∀ x, β * g x = β * f x + r * (bit z i x * bit z j x)) :
    Covariance.mean (Covariance.law p g β) (fun x => word z x w) *
      (A r + B r * Covariance.mean (Covariance.law p f β) (fun x => word z x [i,j])) =
    A r * Covariance.mean (Covariance.law p f β) (fun x => word z x w) +
      B r * Covariance.mean (Covariance.law p f β) (fun x => word z x (i::j::w)) := by
  have hr (x : Spin L) :
      Covariance.ray p g β x =
      Covariance.ray p f β x * (A r + B r * word z x [i,j]) := by
    have h : |bit z i x * bit z j x| = 1 := by rw [abs_mul, bit_abs, bit_abs, one_mul]
    rw [Covariance.ray, Covariance.ray, he x, exp_add, split_exp h, mul_assoc]
    simp [word]
  have hz : Covariance.norm p g β = Covariance.norm p f β *
      (A r + B r * Covariance.mean (Covariance.law p f β) (fun x => word z x [i,j])) := by
    have hfp := Covariance.norm_pos (fun x => (hp x).le)
      (Finset.sum_pos (fun x _ => hp x) Finset.univ_nonempty).ne' f β
    rw [Covariance.mean_law, mul_add, mul_left_comm (Covariance.norm p f β) (B r),
      mul_div_cancel₀ _ hfp.ne']
    unfold Covariance.mean Covariance.norm
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [hr]; ring
  have hnum : Covariance.mean (Covariance.ray p g β) (fun x => word z x w) =
      A r * Covariance.mean (Covariance.ray p f β) (fun x => word z x w) +
      B r * Covariance.mean (Covariance.ray p f β) (fun x => word z x (i::j::w)) := by
    unfold Covariance.mean
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hr]
    simp only [word, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil]
    ring
  have hf := Covariance.norm_pos (fun x => (hp x).le)
    (Finset.sum_pos (fun x _ => hp x) Finset.univ_nonempty).ne' f β
  have hg := Covariance.norm_pos (fun x => (hp x).le)
    (Finset.sum_pos (fun x _ => hp x) Finset.univ_nonempty).ne' g β
  have hrat : Covariance.norm p g β / Covariance.norm p f β =
      A r + B r * Covariance.mean (Covariance.law p f β) (fun x => word z x [i,j]) :=
    (div_eq_iff hf.ne').mpr (hz.trans (mul_comm _ _))
  rw [← hrat]
  simp only [Covariance.mean_law]
  rw [hnum]
  field_simp

theorem moment_reweight {β σ r : ℝ} {z i j : ℤ} {d d' : Draw L}
    (hext : d.2 = d'.2)
    (he : ∀ x, β * energy false σ d'.1 x = β * energy false σ d.1 x +
      r * (bit z i x * bit z j x)) (w : List ℤ) (a : ℝ) :
    moment β σ z d' a w * (A r + B r * moment β σ z d a [i,j]) =
    A r * moment β σ z d a w + B r * moment β σ z d a (i::j::w) := by
  unfold moment law
  rw [← hext]
  exact reweighted (fun _ => exp_pos _) z i j w he

/-- For either sign of the exterior, modify the same internal edge.
The right side involves only three tests of the original two laws. -/
theorem reweight {β σ r : ℝ} {z i j : ℤ} {d d' : Draw L}
    (hext : d.2 = d'.2)
    (he : ∀ x, β * energy false σ d'.1 x = β * energy false σ d.1 x +
      r * (bit z i x * bit z j x)) (w : List ℤ) :
    |delta β σ z d' w| ≤
      (|A r * delta β σ z d w + B r * delta β σ z d (i::j::w)| +
       |B r * delta β σ z d [i,j]|) / (A r - |B r|) := by
  have hr := moment_reweight hext he w
  have hh : delta β σ z d' w * (A r + B r * moment β σ z d 1 [i,j]) =
      (A r * delta β σ z d w + B r * delta β σ z d (i::j::w)) -
      moment β σ z d' (-1) w * (B r * delta β σ z d [i,j]) := by
    unfold delta
    linear_combination hr 1 - hr (-1)
  have hl : A r - |B r| ≤ A r + B r * moment β σ z d 1 [i,j] := by
    have h : |B r * moment β σ z d 1 [i,j]| ≤ |B r| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (moment_abs _ _ _ _ _ _)
    linarith [(abs_le.mp h).1]
  rw [le_div_iff₀ (positive r)]
  refine (mul_le_mul_of_nonneg_left (hl.trans (le_abs_self _)) (abs_nonneg _)).trans ?_
  rw [← abs_mul, hh]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (moment_abs _ _ _ _ _ _)

end

end SpinReweight
