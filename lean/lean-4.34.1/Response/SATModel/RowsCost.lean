module

public import Response.SATModel.Rows62
@[expose] public section

/-!
# Denominator accounting for the 62 by 62 certificate

The signed convolutions and the two-column credit have different
denominators. Only a positive *row* scale is needed: all active
columns share the factor 2^62.
-/
noncomputable section
namespace Response.SATModel.Field.Poles
open Finset

def actual : Ridge :=
  ⟨(diagL : ℝ) / 10^15, (cross : ℝ) / 10^15, (diagR : ℝ) / 10^15,
    fun i => (sx i : ℝ) / 10^17,fun i => (sy i : ℝ) / 10^17⟩

theorem vol_pos : (0:ℝ) < vol := by exact_mod_cast (by decide +kernel : 0 < vol)

theorem determinant : actual.a*actual.c-actual.b^2 = (vol:ℝ)/10^30 := by
  unfold actual vol
  push_cast
  ring

theorem det_pos : 0 < actual.a*actual.c-actual.b^2 := by
  rw [determinant]
  exact div_pos vol_pos (by positivity)

theorem lam_eq {i : ℕ} (hi : i < 62) : (lam i:ℝ) = 10^15 * excess i := by
  rw [(excess_on hi).2]
  unfold lam gridWeight
  push_cast
  ring

theorem lam_pos {i : ℕ} (hi : i < 62) : (0:ℝ) < lam i := by
  rw [lam_eq hi]
  exact mul_pos (by positivity) (excess_on hi).1

theorem tariff_pos {i : ℕ} (hi : i < 62) : (0:ℝ) < tariff i := by
  unfold tariff
  push_cast
  have := lam_pos hi
  have := vol_pos
  positivity

theorem credit_eq (i j : ℕ) :
    (transfer i j:ℝ) = (vol:ℝ)*10^19 * actual.credit i j := by
  simp only [Ridge.credit,Pi.smul_apply,tensor62,Pi.add_apply,Pi.sub_apply,
    determinant,smul_eq_mul]
  unfold actual transfer
  push_cast
  have h := vol_pos.ne'
  field_simp

theorem baseline_eq (i j : ℕ) (hj : j < 62) :
    (baseline i j:ℝ) = (100 * ((i:ℝ)+1) * 2^(i+1+(j+1))) * top62 i j := by
  have h := Nat.succ_le_of_lt hj
  simp only [top62_eq,fromPoles,coeff,baseline,cell_plus _ _ h,cell_minus _ _ h]
  push_cast
  split <;> field_simp <;> ring

theorem fee_eq {i : ℕ} (hi : i < 62) :
    (vol:ℝ)*10^15*2^(i+1+62)*(8444*10^15-(lam i:ℝ)) = (tariff i:ℝ) * fee62 i := by
  unfold tariff fee62
  push_cast
  rw [lam_eq hi]
  have h := (excess_on hi).1.ne'
  field_simp
  ring

theorem invoice_eq {i j : ℕ} (hi : i < 62) (hj : j < 62) :
    (invoiced i j:ℝ) = (tariff i:ℝ) * actual.matrix i j := by
  simp only [Ridge.matrix,Pi.add_apply,Pi.sub_apply,diag62,invoiced]
  push_cast
  rw [baseline_eq i j hj,credit_eq]
  have h : (2:ℝ)^(61-j)*2^(j+1) = 2^62 := by rw [←pow_add,show 61-j+(j+1)=62 by omega]
  have h₀ := fee_eq hi
  norm_num at h₀
  split_ifs <;> try rw [h₀]
  all_goals
    unfold tariff
    push_cast
    simp only [pow_add (2:ℝ) (i+1) (j+1),pow_add (2:ℝ) (i+1) 62]
    linear_combination - (lam i:ℝ) * vol * 10^17 * 100 * ((i:ℝ)+1) * 2^(i+1) * top62 i j * h

#print axioms invoice_eq
end Response.SATModel.Field.Poles
