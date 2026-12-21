module

public import Response.SATSign.FaceHighOuter
@[expose] public section
/-!
# Chord allowance for the martingale envelope
Each degree costs at most ten units of curvature; no derivative estimate
of a fitted function is used.  The first three binomial cells actually
suffice for eight.
-/

noncomputable section
namespace Response.SATSign.Tagged
open Set

theorem three_cells (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    2*t^n + 2*(n:ℝ)*(1-t)*t^(n-1) + (n:ℝ)*((n-1:ℕ):ℝ)*(1-t)^2*t^(n-2) ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    match n with
    | 0 => norm_num; linarith
    | 1 => norm_num; linarith
    | k+2 =>
      have h := mul_nonneg (mul_nonneg
        (show 0 ≤ ((k:ℝ)+2)*((k:ℝ)+1) by positivity)
        (pow_nonneg (sub_nonneg.2 ht.2) 3)) (pow_nonneg ht.1 k)
      change 2*t^(k+2)+2*((k+2:ℕ):ℝ)*(1-t)*t^(k+1) +
        ((k+2:ℕ):ℝ)*((k+1:ℕ):ℝ)*(1-t)^2*t^k ≤ 2 at ih
      change 2*t^(k+3)+2*((k+3:ℕ):ℝ)*(1-t)*t^(k+2) +
        ((k+3:ℕ):ℝ)*((k+2:ℕ):ℝ)*(1-t)^2*t^(k+1) ≤ 2
      push_cast at ih ⊢
      simp only [pow_succ] at ih ⊢
      linarith only [ih,h]

def nodeWeight (n : ℕ) (x : ℝ) := x^2*(1-x^2)^n

def nodeWeight' (n : ℕ) (x : ℝ) :=
  2*x*(1-x^2)^n - 2*x^3*(n:ℝ)*(1-x^2)^(n-1)

def nodeWeight'' (n : ℕ) (x : ℝ) :=
  2*(1-x^2)^n - 10*x^2*(n:ℝ)*(1-x^2)^(n-1)
    + 4*(x^2)^2*(n:ℝ)*((n-1:ℕ):ℝ)*(1-x^2)^(n-2)

theorem cell_deriv (n : ℕ) (t : ℝ) : HasDerivAt (nodeWeight n) (nodeWeight' n t) t := by
  have H := (hasDerivAt_id t).pow 2
  convert H.mul ((H.const_sub (1:ℝ)).pow n) using 1
  · rfl
  · norm_num [nodeWeight'];ring

theorem cell_second (n : ℕ) (t : ℝ) : HasDerivAt (nodeWeight' n) (nodeWeight'' n t) t := by
  have H := ((hasDerivAt_id t).pow 2).const_sub (1:ℝ)
  have J := (((hasDerivAt_id t).pow 3).const_mul (2:ℝ)).mul_const (n:ℝ)
  convert (((hasDerivAt_id t).const_mul (2:ℝ)).mul (H.pow n)).sub (J.mul (H.pow (n-1))) using 1
  · rfl
  · rw [show n-1-1=n-2 by omega]
    norm_num [nodeWeight''];ring

theorem cell_ceiling (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : nodeWeight'' n x ≤ 8 := by
  have ht : 1-x^2 ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2),sub_le_self _ (sq_nonneg _)⟩
  have h := three_cells n ht
  rw [sub_sub_cancel] at h
  unfold nodeWeight''
  linarith only [h,pow_nonneg ht.1 n,mul_nonneg (mul_nonneg (sq_nonneg x)
    (Nat.cast_nonneg (α:=ℝ) n)) (pow_nonneg ht.1 (n-1))]

theorem cell_chord (n : ℕ) {x y a b : ℝ} (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    a*nodeWeight n x+b*nodeWeight n y-nodeWeight n (a*x+b*y) ≤ a*b*(y-x)^2/2 * 8 := by
  let f := fun z : ℝ => 4*z^2-nodeWeight n z
  let d := fun z : ℝ => 8*z-nodeWeight' n z
  have H (z : ℝ) : HasDerivAt f (d z) z := by
    convert (((hasDerivAt_id z).pow 2).const_mul (4:ℝ)).sub (cell_deriv n z) using 1
    · rfl
    · norm_num [d];ring
  have D (z : ℝ) : HasDerivAt d (8-nodeWeight'' n z) z := by
    have hz := ((hasDerivAt_id z).const_mul (8:ℝ)).sub (cell_second n z)
    rw [mul_one] at hz
    exact hz
  have hd : deriv f=d := funext fun t => (H t).deriv
  have hC : ConvexOn ℝ (Icc (0:ℝ) 1) f := by
    apply convexOn_of_deriv2_nonneg' (convex_Icc _ _)
    · exact fun t _ => (H t).differentiableAt.differentiableWithinAt
    · rw [hd]
      exact fun t _ => (D t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [Function.iterate_succ_apply',Function.iterate_one,hd,(D t).deriv]
      exact sub_nonneg.mpr (cell_ceiling n ht)
  have h := hC.2 hx hy ha hb hab
  simp only [smul_eq_mul,f] at h
  have he : a*x^2+b*y^2-(a*x+b*y)^2=a*b*(y-x)^2 := by
    linear_combination -(a*x^2+b*y^2)*hab
  linarith only [h,he]

#print axioms cell_chord
end Response.SATSign.Tagged
