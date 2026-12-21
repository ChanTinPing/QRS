module

public import Response.SATSign.FaceGroupedError
@[expose] public section

namespace Response.SATSign
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem finiteEntrywise_bound (A : ι → ι → ℝ) (x : ι → ℝ)
    {ε : ℝ} (he : 0≤ε) (hA : ∀ i j,|A i j|≤ε) :
    |bilinearRows A x x|≤(Fintype.card ι:ℝ)*ε*∑ i,(x i)^2 := by
  unfold bilinearRows
  have hs : |(∑ i,∑ j,A i j*x i*x j)|≤∑ i,∑ j,|A i j*x i*x j| := by
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _=>(abs_sum_le_sum_abs _ _)))
  have hsum : (∑ i,∑ j,|A i j*x i*x j|)≤∑ i,∑ j,ε*((x i)^2+(x j)^2)/2 := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    rw [abs_mul,abs_mul]
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hA i j) (abs_nonneg (x i))) (abs_nonneg (x j))
    have h₂ : |x i| * |x j|≤((x i)^2+(x j)^2)/2 := by
      have h0 := sq_nonneg (|x i|-|x j|)
      simp only [sub_sq,sq_abs] at h0
      linarith only [h0]
    have h₃ := mul_le_mul_of_nonneg_left h₂ he
    nlinarith only [h,h₃]
  refine hs.trans (hsum.trans (le_of_eq ?_))
  simp_rw [show ∀ a b : ℝ,ε*(a+b)/2=ε/2*a+ε/2*b by intro a b; ring,
      sum_add_distrib]
  simp only [sum_const,nsmul_eq_mul,card_univ]
  simp_rw [← mul_assoc]
  rw [← mul_sum,← mul_sum]
  ring

theorem rawHalf_error {Z W r : ℤ} {t e : ℝ} (hZ : 0<Z) (hW : 0<W)
    (h : |(r:ℝ)/(2*Z)-t|≤e) :
    |((r/(4*W):ℤ):ℝ)/Z-t/(2*W)|≤e/(2*W)+1/Z := by
  have hZr : 0<(Z:ℝ) := by positivity
  have hWr : 0<(W:ℝ) := by positivity
  have hfloor₁ := floor_le_div r (show 0<4*W by positivity)
  have hfloor₂ := div_sub_one_lt_floor r (show 0<4*W by positivity)
  have hround : |((r/(4*W):ℤ):ℝ)-(r:ℝ)/(4*W)|≤1 := by
    push_cast at hfloor₁ hfloor₂
    exact abs_le.2 ⟨by linarith,by linarith⟩
  have hsplit :
      ((r/(4*W):ℤ):ℝ)/Z-t/(2*W)=
        (((r/(4*W):ℤ):ℝ)-(r:ℝ)/(4*W))/Z+((r:ℝ)/(2*Z)-t)/(2*W) := by
    field_simp [hZr.ne',hWr.ne']
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_div,abs_of_pos hZr,abs_of_pos (by positivity : (0:ℝ)<2*W)]
  exact (add_le_add (div_le_div_of_nonneg_right hround hZr.le)
    (div_le_div_of_nonneg_right h (by positivity))).trans (by ring_nf; rfl)

def intSymmetrize (r : ι → ι → ℤ) (W : ι → ℤ) (i j : ι) : ℤ :=
  r i j/(4*W i)+r j i/(4*W j)

noncomputable def rawNormalize (r : ι → ι → ℤ) (K : ι → ι → ℝ)
    (W : ι → ℤ) (Z : ℤ) (i j : ι) : ℝ :=
    Real.sqrt (W i:ℝ)*Real.sqrt (W j:ℝ)*
      (((intSymmetrize r W i j:ℤ):ℝ)/Z-(K i j/(2*W i)+K j i/(2*W j)))

omit [Fintype ι] [DecidableEq ι] in
/-- Literal symmetrization, including both directed divisions by 4W,
in orthonormal coordinates. No positivity of a signed matrix is assumed. -/
theorem rawNormalize_entry (r : ι → ι → ℤ) (K : ι → ι → ℝ) (W : ι → ℤ)
    {Z : ℤ} {e : ℝ} (hZ : 0<Z) (he : 0≤e)
    (hW0 : ∀ i,2≤W i) (hW1 : ∀ i,W i≤9312)
    (hK : ∀ i j,|(r i j:ℝ)/(2*Z)-K i j|≤e) (i j : ι) :
    |rawNormalize r K W Z i j|≤69*e+18624/(Z:ℝ) := by
  let s := fun i=>Real.sqrt (W i:ℝ)
  have hpos (i : ι) : 0<s i := Real.sqrt_pos.2 (by exact_mod_cast (show 0<W i by have := hW0 i; omega))
  have hsq (i : ι) : (s i)^2=(W i:ℝ) := Real.sq_sqrt (by exact_mod_cast (show 0≤W i by have := hW0 i; omega))
  have hrat (i j : ι) : s i/s j≤69 := by
    apply (div_le_iff₀ (hpos j)).2
    have h0 : (2:ℝ)≤(W j:ℝ) := by exact_mod_cast hW0 j
    have h1 : (W i:ℝ)≤9312 := by exact_mod_cast hW1 i
    nlinarith only [h0,h1,hsq i,hsq j,(hpos i).le,(hpos j).le,
      sq_nonneg (s i-69*s j)]
  have hprod : s i*s j≤9312 := by
    have h1 : (W i:ℝ)≤9312 := by exact_mod_cast hW1 i
    have h2 : (W j:ℝ)≤9312 := by exact_mod_cast hW1 j
    nlinarith only [h1,h2,hsq i,hsq j,sq_nonneg (s i-s j)]
  have hbound (i j : ι) :=
    rawHalf_error hZ (show 0<W i by have := hW0 i; omega) (hK i j)
  have hZr : 0<(Z:ℝ) := by positivity
  let a (i j : ι) : ℝ := ((r i j/(4*W i):ℤ):ℝ)/Z-K i j/(2*W i)
  have hR : rawNormalize r K W Z i j = s i*s j*(a i j+a j i) := by
    unfold rawNormalize intSymmetrize a s
    push_cast
    ring
  rw [hR,abs_mul,abs_of_nonneg (mul_nonneg (hpos i).le (hpos j).le)]
  have hAbs := (abs_add_le (a i j) (a j i)).trans (add_le_add (hbound i j) (hbound j i))
  refine (mul_le_mul_of_nonneg_left hAbs (mul_nonneg (hpos i).le (hpos j).le)).trans ?_
  have hfactor :
      s i*s j*(e/(2*W i)+1/Z+(e/(2*W j)+1/Z)) =
      (e/2)*(s j/s i+s i/s j)+2/(Z:ℝ)*(s i*s j) := by
    rw [← hsq i,← hsq j]
    field_simp [(hpos i).ne',(hpos j).ne',hZr.ne']
    ring
  rw [hfactor]
  have hx := mul_le_mul_of_nonneg_left (add_le_add (hrat j i) (hrat i j))
    (show 0≤e/2 by positivity)
  have hy := mul_le_mul_of_nonneg_left hprod (show 0≤2/(Z:ℝ) by positivity)
  rw [show (18624:ℝ)/Z=2/(Z:ℝ)*9312 by ring]
  linarith only [hx,hy]

end Response.SATSign
