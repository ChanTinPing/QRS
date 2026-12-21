module

public import Response.SATModel.OutputNorm
@[expose] public section

/-!
# Signed tests may now be arbitrary moment vectors

A two-column refund uses *absolute* errors in the Gram table, but
test-norm errors in the two assignments. This extension lets the
finite compression use coordinate vectors, not just combinations of
positive-survival atoms.
-/

noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real Finset
open ER (Law)
open scoped RealInnerProductSpace

theorem form_bill {ι : Type} [Fintype ι] (K : Form) (v : ι → ℝ) (X : ι → Space) :
    bill (fun x y => K x y) v X = K (∑ i, v i • X i) (∑ j, v j • X j) := by
  simp only [bill,quad,map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem Passive.tests {K : Form} (hk : Passive K) :
    PositiveOn (fun x y => K x y) (fun _ => True) := by
  intro τ _ v x _
  rw [form_bill]
  exact hk.pos _

theorem Passive.refund {K : Form} (hk : Passive K) {x p q : Space} {δ X Y A B C : ℝ}
    (hδ : 0 ≤ δ)
    (hx : |K x p - X| ≤ δ*‖x‖) (hy : |K x q - Y| ≤ δ*‖x‖)
    (ha : K p p ≤ A - 3*δ) (hb : |K p q - B| ≤ δ) (hc : K q q ≤ C - 3*δ)
    (hdet : 0 < A*C-B^2) :
    refund A B C X Y ≤ K x x + 2*δ*‖x‖^2 := by
  have h := pay_pair (S := fun _ => True) (K := fun x y => K x y) (H:=‖x‖) (X:=X) (Y:=Y) hk.tests (fun s t _ _ => hk.symm s t)
    (fun _ : Unit => (1:ℝ)) (x := fun _ => x) (fun _ => trivial)
    (p := p) (q := q) trivial trivial hδ
    (by simpa only [column,Fintype.sum_unique,one_mul] using hx)
    (by simpa only [column,Fintype.sum_unique,one_mul] using hy)
    ha hb hc hdet
  simpa only [form_bill,Fintype.sum_unique,one_smul] using h

abbrev canopy := extend ceiling

theorem rebate_passive {d : ℝ} {P : Law} (hp : Alive P) (hd : 6.4 ≤ d)
    (h₁ : moment P 1 ≤ 0.82) (h₂ : moment P 2 ≤ 0.713) :
    Passive (canopy - responseForm d P) := by
  have h := (response_tested hp.1 (le_trans (by norm_num) hd)).passive
  constructor
  · intro x y
    simp only [_root_.sub_apply,canopy,envelope_tested.passive.symm x y,
      responseForm,h.symm x y]
  · intro x
    exact sub_nonneg.mpr (sandwich hp.1 hd h₁ h₂ x).2.1
  · intro x
    exact (sub_le_self _ (h.pos x)).trans (envelope_tested.passive.cap x)

theorem refund_form {K : Form} (hk : Passive (canopy - K))
    {x p q : Space} {X Y A B C : ℝ}
    (hx : |(canopy-K) x p - X| ≤ 0.00005*‖x‖)
    (hy : |(canopy-K) x q - Y| ≤ 0.00005*‖x‖)
    (ha : (canopy-K) p p ≤ A - 0.00015) (hb : |(canopy-K) p q - B| ≤ 0.00005)
    (hc : (canopy-K) q q ≤ C - 0.00015) (hdet : 0 < A*C-B^2) :
    K x x ≤ canopy x x + 0.0001*‖x‖^2 - refund A B C X Y := by
  have h := hk.refund (by norm_num) hx hy (A:=A) (C:=C)
    (by linarith only [ha]) hb (by linarith only [hc]) hdet
  simp only [_root_.sub_apply] at h
  linarith only [h]

#print axioms refund_form
end Response.SATModel.Field
