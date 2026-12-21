module

public import Response.Cube.Spine
@[expose] public section

noncomputable section
open Set MeasureTheory
namespace Response.Cube.Ideal.Spine

def primitiveStep (d : ℕ) (r t : ℝ) := 2*((r+cavityA d t)^3-r^3)/3

def series (d : ℕ) (r : ℝ) (k : ℕ) (t : ℝ) :=
  1/r^2 * (primitiveStep d r t)^k / k.factorial

theorem primitiveStep_deriv (d : ℕ) (r : ℝ) {t : ℝ} (lo : 0 ≤ t)
    (small : t^3 ≤ 1/2) :
    HasDerivAt (primitiveStep d r) (2*survivalAt d t*(r+cavityA d t)^2) t := by
  have der := (cavity_law d small).derivative t (right_mem_Icc.mpr lo)
  convert (((((der.const_add r).pow 3).sub_const (r^3)).const_mul 2).div_const 3) using 1
  · rfl
  unfold survivalAt
  norm_num
  ring

theorem series_integral (d k : ℕ) {r t : ℝ} (hr : 0 < r) (lo : 0 ≤ t)
    (small : t^3 ≤ 1/2) :
    (∫ s in (0:ℝ)..t, 2*survivalAt d s*(r+cavityA d s)^2 * series d r k s) =
      series d r (k+1) t := by
  have cont : Continuous (cavityA d) := (clockIso d).symm.continuous
  have h : ∀ s ∈ uIcc 0 t, HasDerivAt (series d r (k+1))
      (2*survivalAt d s*(r+cavityA d s)^2 * series d r k s) s := by
    rw [uIcc_of_le lo]
    intro s hs
    have der := primitiveStep_deriv d r hs.1 ((pow_le_pow_left₀ hs.1 hs.2 3).trans small)
    convert (((der.pow (k+1)).const_mul (1/r^2)).div_const (↑(k+1).factorial : ℝ)) using 1
    · rfl
    unfold series
    rw [Nat.factorial_succ,Nat.add_sub_cancel]
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h]
  · simp [series,primitiveStep,cavity_zero]
  · apply Continuous.intervalIntegrable
    unfold series survivalAt primitiveStep
    fun_prop

inductive Built (d : ℕ) : ℕ → Spine → Prop where
  | nil : Built d 0 empty
  | cons {k : ℕ} {P : Spine} (n m : ℕ) (sib : Bool) (hm : d-2 ≤ m+1)
      (p : Built d k P) : Built d (k+1) (P.extend d n m sib)

theorem factorial_bound {d k : ℕ} {P : Spine} (p : Built d k P) {r t : ℝ}
    (hr : 0 < r) (lo : 0 ≤ t) (hi : t ≤ 1) (small : t^3 ≤ 1/2) :
    P.potential r t ≤ series d r k t := by
  induction p generalizing t with
  | nil =>
    have h : ∀ x, empty.weight r t x = 1/r^2 := by
      intro x
      rw [weight,indicator_of_mem (show x ∈ empty.below t from ⟨mem_univ _,lo⟩)]
      change 1/(r+0)^2 = _
      rw [add_zero]
    simp [potential,h,series]
  | @cons k P n m sib hm _ ih =>
    have cont : Continuous (cavityA d) := (clockIso d).symm.continuous
    rw [← series_integral d k hr lo small]
    apply extend_bound P d n m sib hm hr lo hi small
    · unfold series primitiveStep
      fun_prop
    intro s hs
    exact ih hs.1 (hs.2.trans hi) ((pow_le_pow_left₀ hs.1 hs.2 3).trans small)

theorem path_bound {d k : ℕ} {P : Spine} (p : Built d k P) {r t : ℝ}
    (hr : 0 < r) (lo : 0 ≤ t) (hi : t ≤ 1) (small : t^3 ≤ 1/2) :
    P.X.μ.real (P.below t) ≤ (r+t)^2 * series d r k t :=
  (P.probability_le hr lo).trans
    (mul_le_mul_of_nonneg_left (factorial_bound p hr lo hi small) (sq_nonneg _))

end Response.Cube.Ideal.Spine
