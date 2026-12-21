module

public import Response.SATSign.FaceTaylor
@[expose] public section

namespace Response.SATSign
open Set Finset

/-- Invert the exact slope of the unweighted penalty. The larger root is
the unique solution on y≥0; the smaller root is outside that domain. -/
noncomputable def lossInverse (b n r : ℝ) : ℝ :=
  let d := 2-3*b
  let C := (1-b)*n+r
  ((C+Real.sqrt (C^2-b*d*n^2))/d)^2-n^2

theorem lossInverse_spec {b n r : ℝ} (_hb : 0≤b) (hb' : b<1/2)
    (hn : 0<n) (hr : 0≤r) :
    0≤lossInverse b n r ∧ deriv (loss b n) (lossInverse b n r)=r := by
  set d : ℝ := 2-3*b with hd
  set C : ℝ := (1-b)*n+r with hC
  set Δ : ℝ := C^2-b*d*n^2 with hΔ
  set m : ℝ := (C+Real.sqrt Δ)/d with hm
  have hd0 : 0<d := by linarith only [hd,hb']
  have hC0 : 0≤(1-b)*n := mul_nonneg (by linarith only [hb']) hn.le
  have hCC : (1-b)*n≤C := by linarith only [hC,hr]
  have hl0 : 0≤(1-2*b)*n := mul_nonneg (by linarith only [hb']) hn.le
  have hC2 := pow_le_pow_left₀ hC0 hCC 2
  have hlow : ((1-2*b)*n)^2≤Δ := by
    rw [hΔ,hd]
    convert sub_le_sub_right hC2 (b*(2-3*b)*n^2) using 1 ; ring
  have hΔ0 : 0≤Δ := (sq_nonneg _).trans hlow
  have hroot := (Real.le_sqrt hl0 hΔ0).2 hlow
  have hmn : n≤m := by
    rw [hm,le_div_iff₀ hd0]
    nlinarith only [hd,hCC,hroot]
  have hm0 : 0<m := hn.trans_le hmn
  have hM : d*m=C+Real.sqrt Δ := by
    rw [hm]
    field_simp [hd0.ne']
  have he : d*m^2-2*C*m+b*n^2=0 := by
    have he' : (d*m-C)^2=Δ := by rw [hM,add_sub_cancel_left,Real.sq_sqrt hΔ0]
    have hz : d*(d*m^2-2*C*m+b*n^2)=0 := by nlinarith only [he',hΔ]
    exact (mul_eq_zero.mp hz).resolve_left hd0.ne'
  have hdef : lossInverse b n r=m^2-n^2 := by rw [lossInverse,hm,hΔ,hC,hd]
  rw [hdef]
  constructor
  · linarith only [pow_le_pow_left₀ hn.le hmn 2]
  · have hs : n^2+(m^2-n^2)=m^2 := by ring
    have hdom : 0<n^2+(m^2-n^2) := by rw [hs]; positivity
    rw [loss_deriv_formula hdom,hs,Real.sqrt_sq hm0.le,← hd]
    field_simp [hm0.ne']
    nlinarith only [he,hC]

@[simp] theorem lossDeriv_zero {b n : ℝ} (hn : 0<n) :
    deriv (loss b n) 0=0 := by
  rw [loss_deriv_formula (by positivity : 0<n^2+0),add_zero,Real.sqrt_sq hn.le]
  field_simp
  ring

theorem lossInverse_upper {b n r y : ℝ} (hb : 0≤b) (hb' : b<1/2)
    (hn : 0<n) (hr : 0≤r) (hy : 0≤y) (h : deriv (loss b n) y≤r) :
    y≤lossInverse b n r := by
  obtain ⟨hm,hs⟩ := lossInverse_spec hb hb' hn hr
  by_contra! hy'
  have hmono := @loss_deriv_strictMono b n 0 (max y (lossInverse b n r)) hb hb' hn le_rfl
  exact (not_lt_of_ge (h.trans hs.ge))
    (hmono ⟨hm,le_max_right _ _⟩ ⟨hy,le_max_left _ _⟩ hy')

theorem lossInverse_lower {b n r y : ℝ} (hb : 0≤b) (hb' : b<1/2)
    (hn : 0<n) (hr : 0≤r) (hy : 0≤y) (h : r≤deriv (loss b n) y) :
    lossInverse b n r≤y := by
  obtain ⟨hm,hs⟩ := lossInverse_spec hb hb' hn hr
  by_contra! hy'
  have hmono := @loss_deriv_strictMono b n 0 (max y (lossInverse b n r)) hb hb' hn le_rfl
  exact (not_lt_of_ge (hs.le.trans h))
    (hmono ⟨hy,le_max_left _ _⟩ ⟨hm,le_max_right _ _⟩ hy')

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Exact center-radius row formula, so standard integer signed matvec
and its companion with |J| certify optimum linear replies at once. -/
theorem signed_row_midradius (A : ι → ι → ℝ) (l u : ι → ℝ) (hlu : ∀ j,l j≤u j) (i : ι) :
    rowLower A l u i =
      (rowResponse A (l+u) i-rowResponse (fun i j=>|A i j|) (u-l) i)/2 ∧
    rowUpper A l u i =
      (rowResponse A (l+u) i+rowResponse (fun i j=>|A i j|) (u-l) i)/2 := by
  constructor
  · unfold rowLower rowResponse
    rw [← sum_sub_distrib,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro j _
    simp only [Pi.add_apply,Pi.sub_apply]
    by_cases ha : 0≤A i j
    · rw [min_eq_left (mul_le_mul_of_nonneg_left (hlu j) ha),abs_of_nonneg ha]; ring
    · rw [min_eq_right (mul_le_mul_of_nonpos_left (hlu j) (le_of_not_ge ha)),abs_of_neg (lt_of_not_ge ha)]; ring
  · unfold rowUpper rowResponse
    rw [← sum_add_distrib,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro j _
    simp only [Pi.add_apply,Pi.sub_apply]
    by_cases ha : 0≤A i j
    · rw [max_eq_right (mul_le_mul_of_nonneg_left (hlu j) ha),abs_of_nonneg ha]; ring
    · rw [max_eq_left (mul_le_mul_of_nonpos_left (hlu j) (le_of_not_ge ha)),abs_of_neg (lt_of_not_ge ha)]; ring

end Response.SATSign
