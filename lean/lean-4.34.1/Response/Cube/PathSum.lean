module

public import Response.Cube.Factorial
@[expose] public section

noncomputable section
open Set MeasureTheory
namespace Response.Cube.Ideal.Spine

theorem primitive_log {d : ℕ} (hd : 4 ≤ d) {r t : ℝ}
    (hr : 0 < r) (scale : d*r^3 = 1) (ht : 0 < t) (small : t^3 ≤ 1/2) :
    9*d*primitiveStep d r t ≤ 132 * Real.log (2+d*t^3) := by
  have e := (cavity_law d small).exp_upper hd ht small
  have x : 0 ≤ d*t^3 := by positivity
  have f : Real.exp ((d:ℝ)*cavityA d t^3/2) ≤ (2+d*t^3)^2 := e.trans (by nlinarith)
  have l := Real.log_le_log (Real.exp_pos _) f
  rw [Real.log_exp,Real.log_pow] at l
  push_cast at l
  have half : 1/2 ≤ Real.log (2+d*t^3) := by
    apply le_trans _ (Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ 2+d*t^3))
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have p := (cavity_range d ht.le).1
  have cub : (r+cavityA d t)^3 ≤ 4*(r^3 + cavityA d t^3) := by
    linarith only [mul_nonneg (add_nonneg hr.le p) (sq_nonneg (r-cavityA d t))]
  unfold primitiveStep
  linarith only [mul_le_mul_of_nonneg_left cub (Nat.cast_nonneg (α:=ℝ) d),scale,l,half]

theorem primitive_nonneg (d : ℕ) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    0 ≤ primitiveStep d r t := by
  have a := (cavity_range d ht.le).1
  have l := pow_le_pow_left₀ hr.le (le_add_of_nonneg_right a) 3
  unfold primitiveStep
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr l)) (by norm_num)

theorem adjust {d : ℕ} {r t : ℝ} (hr : 0 < r) (scale : d*r^3 = 1)
    (ht : 0 < t) : (r+t)^2/r^2 ≤ (2+d*t^3)^2 := by
  rw [← div_pow]
  have e : (t/r)^3 = d*t^3 := by
    rw [div_pow,div_eq_iff (by positivity)]
    linarith [congrArg (fun z : ℝ => z*t^3) scale]
  have h : (r+t)/r ≤ 2+d*t^3 := by
    rw [add_div,div_self hr.ne',← e]
    by_cases p : t/r ≤ 1
    · linarith [pow_nonneg (by positivity : 0 ≤ t/r) 3]
    · have a := pow_le_pow_right₀ (le_of_not_ge p) (show (1:ℕ) ≤ 3 by decide)
      linarith [pow_one (t/r)]
  exact pow_le_pow_left₀ (by positivity) h 2

theorem sum_series {d : ℕ} (hd : 4 ≤ d) {r t : ℝ}
    (hr : 0 < r) (scale : d*r^3 = 1) (ht : 0 < t) (small : t^3 ≤ 1/2) (L : ℕ) :
    ∑ k ∈ Finset.range L, (9*(d:ℝ))^k*((r+t)^2 * series d r k t) ≤
      (2+d*t^3)^134 := by
  have hn := primitive_nonneg d hr ht
  calc
    _ = (r+t)^2/r^2 * ∑ k ∈ Finset.range L, (9*d*primitiveStep d r t)^k/k.factorial := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_pow]
      unfold series
      ring
    _ ≤ (2+d*t^3)^2 * Real.exp (132 * Real.log (2+d*t^3)) :=
      mul_le_mul (adjust hr scale ht)
        ((Real.sum_le_exp_of_nonneg (by positivity) L).trans
          (Real.exp_le_exp.mpr (primitive_log hd hr scale ht small)))
        (Finset.sum_nonneg fun _ _ => by positivity) (sq_nonneg _)
    _ = _ := by
      rw [show (132:ℝ) = (↑(132:ℕ) : ℝ) by norm_num,Real.exp_natCast_mul,
        Real.exp_log (by positivity),← pow_add]


/-- A direction, a continuing child and a child attaining the maximum
for each level. Equal, unused and invalid codes may be discarded. -/
abbrev Code (d k : ℕ) := Fin k → Fin d × Fin 3 × Fin 3

theorem code_card (d k : ℕ) : (Fintype.card (Code d k) : ℝ) = (9*(d:ℝ))^k := by
  simp [Code]
  ring

def events (d : ℕ) (P : ∀ k, Code d k → Spine) (L : ℕ) (t : ℝ) :=
  ∑ k ∈ Finset.range L, ∑ i : Code d k, (P k i).X.μ.real ((P k i).below t)

private theorem all_paths_at {d : ℕ} (hd : 4 ≤ d) {t : ℝ} (ht : 0 < t)
    (hi : t ≤ 1) (small : t^3 ≤ 1/2) {r : ℝ} (hr : 0 < r) (scale : d*r^3 = 1) (L : ℕ)
    (P : ∀ k, Code d k → Spine) (ok : ∀ k i, Built d k (P k i)) :
    events d P L t ≤ (2+d*t^3)^134 := by
  unfold events
  calc
    _ ≤ ∑ k ∈ Finset.range L, (9*(d:ℝ))^k*((r+t)^2 * series d r k t) := by
      refine Finset.sum_le_sum ?_
      intro k _
      rw [← code_card d k]
      calc
        _ ≤ ∑ _i : Code d k, (r+t)^2 * series d r k t :=
          Finset.sum_le_sum (fun i _ => path_bound (ok k i) hr ht.le hi small)
        _ = _ := by simp
    _ ≤ _ := sum_series (d := d) (r := r) (t := t) hd hr scale ht small L

theorem all_paths {d : ℕ} (hd : 4 ≤ d) {t : ℝ} (ht : 0 < t)
    (hi : t ≤ 1) (small : t^3 ≤ 1/2) (L : ℕ)
    (P : ∀ k, Code d k → Spine) (ok : ∀ k i, Built d k (P k i)) :
    events d P L t ≤ (2+d*t^3)^134 := by
  have existsScale : ∃ r : ℝ, 0 < r ∧ (d:ℝ)*r^3 = 1 := by
    have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    refine ⟨1/(base d)^1000, ?_, ?_⟩
    · unfold base
      positivity
    · rw [one_div,inv_pow,← pow_mul,show (1000:ℕ)*3 = 3000 by decide,← base_pow hd']
      exact mul_inv_cancel₀ hd'.ne'
  obtain ⟨r,hr,scale⟩ := existsScale
  exact all_paths_at (d := d) (t := t) hd ht hi small (r := r) hr scale L P ok

end Response.Cube.Ideal.Spine
