module

public import SATTaggedKnot
@[expose] public section

/-! The inner interpolation budget uses only one unsigned sum bound,
independent of the martingale slope selected at the knot. -/
noncomputable section
namespace Response.SATSign.Tagged.Packing
open Set Finset

theorem eval_at_one (L : List Nat) : evalAt 1 L = L.sum := by
  induction L with
  | nil => simp [evalAt]
  | cons a L ih => simp [evalAt,ih]

theorem eval_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (L : List Nat) :
    0 ≤ evalAt x L ∧ evalAt x L ≤ evalAt y L := by
  induction L with
  | nil => simp [evalAt]
  | cons a L ih =>
    simp only [evalAt]
    exact ⟨add_nonneg (by positivity) (mul_nonneg hx ih.1),
      add_le_add (le_refl _) (mul_le_mul hxy ih.2 ih.1 (hx.trans hxy))⟩

theorem col_sum {r : ℕ} (W : List Nat) (hw : W.length = r) (d S : ℝ) :
    (∑ i ∈ range r, column W d S i) = d*((W.sum:ℝ)/S) := by
  have h := terms 1 W
  simp only [eval_at_one,hw,one_pow,mul_one] at h
  simp only [column,← mul_sum,← sum_div,h]

theorem flow {A B C K : List Nat} {r D Q S M : ℕ}
    (ha : A.length = r) (hb : B.length = r) (hc : C.length = r)
    (hQ : 0 < Q) (hS : 0 < S)
    (hAC : ∀ i < r, C.getD i 0 ≤ A.getD i 0)
    (hM : D*(A.sum*S + B.sum*K.sum) ≤ M*Q*S)
    (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
    let d := (D:ℝ)/Q
    (∀ i ∈ range r, 0 ≤ column A d S i + column B d S i*KernelVal S K z -
      column C d S i*z^2) ∧
    (∑ i ∈ range r, (column A d S i + column B d S i*KernelVal S K z -
      column C d S i*z^2)) ≤ (M:ℝ)/S := by
  let d := (D:ℝ)/Q
  have hd : 0 ≤ d := by unfold d; positivity
  have hE := eval_mono hz.1 hz.2 (0::K)
  rw [eval_at_one,List.sum_cons,zero_add] at hE
  have hKn : 0 ≤ KernelVal S K z := div_nonneg hE.1 (by positivity)
  have hKu : KernelVal S K z ≤ (K.sum:ℝ)/S := div_le_div_of_nonneg_right hE.2 (by positivity)
  constructor
  · intro i hi
    have hC : 0 ≤ column C d S i := by unfold column coeff; positivity
    have hB : 0 ≤ column B d S i := by unfold column coeff; positivity
    have hA : column C d S i ≤ column A d S i :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hAC i (mem_range.mp hi))) (by positivity)) hd
    exact sub_nonneg.mpr (((mul_le_of_le_one_right hC (pow_le_one₀ hz.1 hz.2)).trans hA).trans
      (le_add_of_nonneg_right (mul_nonneg hB hKn)))
  · rw [sum_sub_distrib,sum_add_distrib,← sum_mul,← sum_mul,col_sum A ha,col_sum B hb,col_sum C hc]
    have hp := mul_le_mul_of_nonneg_left hKu (show 0 ≤ d * ((B.sum:ℝ)/S) by positivity)
    refine le_trans (sub_le_self _ (by positivity)) ((add_le_add (le_refl _) hp).trans ?_)
    have hh := Nat.cast_le (α:=ℝ) |>.mpr hM
    simp only [Nat.cast_mul,Nat.cast_add] at hh
    unfold d
    field_simp
    linarith only [hh]

#print axioms flow
end Response.SATSign.Tagged.Packing
