module

public import Response.SATModel.Splice
@[expose] public section

/-!
# Recovering a positive loss by low-rank probes

No approximation of the entire operator is involved. The estimates
refer only to the selected columns and their small mutual Gram matrix.
-/

noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Finset
open ER (Law UnitInterval)

section General
variable {α : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
  {K : α → α → ℝ} {S : α → Prop}

def bill (K : α → α → ℝ) (v : ι → ℝ) (x : ι → α) :=
  quad v fun i j => K (x i) (x j)

def column (K : α → α → ℝ) (v : ι → ℝ) (x : ι → α) (p : α) :=
  ∑ i, v i * K (x i) p

def PositiveOn (K : α → α → ℝ) (S : α → Prop) :=
  ∀ {τ : Type} [Fintype τ] (v : τ → ℝ) (x : τ → α), (∀ i, S (x i)) → 0 ≤ bill K v x

theorem price_test (hk : PositiveOn K S)
    (hsym : ∀ s t, S s → S t → K s t = K t s)
    (v : ι → ℝ) {x : ι → α} (hx : ∀ i, S (x i))
    (w : κ → ℝ) {y : κ → α} (hy : ∀ i, S (y i)) :
    2 * (∑ j, w j * column K v x (y j)) ≤ bill K v x + bill K w y := by
  have h : ∀ i, S ((Sum.elim x y) i) := by
    rintro (i|j)
    · exact hx i
    · exact hy j
  have hh := hk (Sum.elim v (fun j => -w j)) (Sum.elim x y) h
  simp only [bill,quad,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    sum_add_distrib] at hh
  have he : (∑ i, ∑ j, v i * (-w j) * K (x i) (y j)) =
      -(∑ j, w j * column K v x (y j)) := by
    rw [sum_comm]
    simp only [column,mul_sum,← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    ring
  have hf : (∑ j, ∑ i, -w j * v i * K (y j) (x i)) =
      -(∑ j, w j * column K v x (y j)) := by
    simp only [column,mul_sum,← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    rw [hsym _ _ (hy _) (hx _)]
    ring
  rw [he,hf] at hh
  simp only [neg_mul_neg] at hh
  unfold bill quad
  linarith only [hh]

/-- Approximate a scalar cross term and pay once for its error. -/
private theorem column_cost {x y H δ : ℝ} (herr : |x-y| ≤ δ*H) (hδ : 0 ≤ δ) (a : ℝ) :
    2*a*y ≤ 2*a*x + δ*(H^2+a^2) := by
  have ha := mul_le_mul_of_nonneg_left herr (abs_nonneg a)
  rw [← abs_mul] at ha
  have hb := mul_nonneg hδ (sq_nonneg (H-|a|))
  have hc := (abs_le.mp ha).1
  rw [sub_sq,sq_abs] at hb
  linarith only [hb,hc]

/-- The two selected columns need not be orthogonal. Each price in the
small test matrix includes a common diagonal margin 4δ. -/
theorem test_pair (hk : PositiveOn K S)
    (hsym : ∀ s t, S s → S t → K s t = K t s)
    (v : ι → ℝ) {x : ι → α} (hx : ∀ i, S (x i))
    {p q : α} (hp : S p) (hq : S q)
    {H δ X Y A B C : ℝ} (hδ : 0 ≤ δ)
    (hx' : |column K v x p - X| ≤ δ*H)
    (hy' : |column K v x q - Y| ≤ δ*H)
    (ha : K p p ≤ A - 3*δ) (hb : |K p q - B| ≤ δ) (hc : K q q ≤ C - 3*δ)
    (a b : ℝ) :
    2*a*X+2*b*Y ≤ bill K v x + 2*δ*H^2 + (A*a^2 + 2*B*a*b + C*b^2) := by
  have h := price_test hk hsym v hx ![a,b] (y := ![p,q]) (by
    intro i
    fin_cases i
    · exact hp
    · exact hq)
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at h
  have hpq : bill K ![a,b] ![p,q] =
      K p p*a^2 + 2*K p q*a*b + K q q*b^2 := by
    simp only [bill,quad,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
      hsym q p hq hp]
    ring
  rw [hpq] at h
  have ho : 2*(K p q-B)*a*b ≤ δ*(a^2+b^2) := by
    have h1 := mul_le_mul_of_nonneg_right hb (abs_nonneg (a*b))
    rw [← abs_mul] at h1
    have h2 := mul_nonneg hδ (sq_nonneg (|a|-|b|))
    rw [sub_sq,sq_abs,sq_abs,mul_assoc 2,← abs_mul] at h2
    linarith only [h2,(abs_le.mp h1).2]
  have da := mul_le_mul_of_nonneg_right ha (sq_nonneg a)
  have db := mul_le_mul_of_nonneg_right hc (sq_nonneg b)
  linarith only [da,db,ho,h,column_cost hx' hδ a,column_cost hy' hδ b,
    mul_nonneg hδ (sq_nonneg a),mul_nonneg hδ (sq_nonneg b)]

def refund (A B C X Y : ℝ) :=
  (C*X^2 - 2*B*X*Y + A*Y^2) / (A*C-B^2)

theorem pay_pair (hk : PositiveOn K S)
    (hsym : ∀ s t, S s → S t → K s t = K t s)
    (v : ι → ℝ) {x : ι → α} (hx : ∀ i, S (x i))
    {p q : α} (hp : S p) (hq : S q)
    {H δ X Y A B C : ℝ} (hδ : 0 ≤ δ)
    (hx' : |column K v x p - X| ≤ δ*H)
    (hy' : |column K v x q - Y| ≤ δ*H)
    (ha : K p p ≤ A - 3*δ) (hb : |K p q - B| ≤ δ) (hc : K q q ≤ C - 3*δ)
    (hdet : 0 < A*C-B^2) :
    refund A B C X Y ≤ bill K v x + 2*δ*H^2 := by
  let a := (C*X-B*Y)/(A*C-B^2)
  let b := (A*Y-B*X)/(A*C-B^2)
  have h1 : A*a+B*b=X := by
    unfold a b
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_eq_iff hdet.ne']
    ring
  have h2 : B*a+C*b=Y := by
    unfold a b
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_eq_iff hdet.ne']
    ring
  have hpq : refund A B C X Y = a*X+b*Y := by
    unfold refund a b
    ring
  have h := test_pair hk hsym v hx hp hq hδ hx' hy' ha hb hc a b
  rw [hpq]
  linarith only [h,congrArg (a * ·) h1,congrArg (b * ·) h2]

end General

def loss (d : ℝ) (P : Law) (s t : UnitInterval) := ceiling s t - entry d P s t

variable {d : ℝ} {P : Law} {ι : Type} [Fintype ι]

theorem loss_sub (d : ℝ) (P : Law) (v : ι → ℝ) (s : ι → UnitInterval) :
    bill (loss d P) v s = bill ceiling v s - bill (entry d P) v s := by
  simp only [bill,quad,loss,mul_sub,sum_sub_distrib]

theorem loss_pos (hp : ∀ᵐ z ∂P.toMeasure, 0 < z.val) (hd : 6.4 ≤ d)
    (h₁ : moment P 1 ≤ 0.82) (h₂ : moment P 2 ≤ 0.713) :
    PositiveOn (loss d P) (fun a => 0 < a.val) := by
  intro τ _ v a ha
  rw [loss_sub]
  exact sub_nonneg.mpr (entry_upper hp hd h₁ h₂ v ha)

/-- Two probes in the actual marked Poisson arm. The column errors
are against v, not absolute errors in each matrix entry. -/
theorem recovered (hp : ∀ᵐ z ∂P.toMeasure, 0 < z.val) (hd : 6.4 ≤ d)
    (h₁ : moment P 1 ≤ 0.82) (h₂ : moment P 2 ≤ 0.713)
    (v : ι → ℝ) {s : ι → UnitInterval} (hs : ∀ i, 0 < (s i).val)
    {p q : UnitInterval} (hl : 0 < p.val) (hr : 0 < q.val)
    {H X Y A B C : ℝ}
    (hx : |column (loss d P) v s p - X| ≤ 0.00005*H)
    (hy : |column (loss d P) v s q - Y| ≤ 0.00005*H)
    (ha : loss d P p p ≤ A - 0.00015) (hb : |loss d P p q - B| ≤ 0.00005)
    (hc : loss d P q q ≤ C - 0.00015)
    (hdet : 0 < A*C-B^2) :
    bill (entry d P) v s ≤ bill ceiling v s + 0.0001*H^2 - refund A B C X Y := by
  have he (u w : UnitInterval) (hu : 0 < u.val) (hw : 0 < w.val) :
      loss d P u w = loss d P w u := by
    rw [loss,loss,ceiling_symm,entry_symm hp (by linarith only [hd]) hu hw]
  have h := pay_pair (loss_pos hp hd h₁ h₂) he v hs hl hr (by norm_num) hx hy
    (A := A) (C := C) (by linarith only [ha]) hb (by linarith only [hc]) hdet
  rw [loss_sub] at h
  linarith only [h]

#print axioms pay_pair
#print axioms recovered
end Response.SATModel.Field
