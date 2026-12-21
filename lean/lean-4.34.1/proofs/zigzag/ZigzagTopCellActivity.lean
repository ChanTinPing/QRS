module

public import ZigzagResidualActivity
@[expose] public section

/-! The actual top-size activity in the product-law placement
expansion. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {X : Type} [DecidableEq X]

def topActivity (V : Finset X) (rows cols : Finset (Finset X)) (b : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ c ∈ (cellCatalogue (J:=cols) V (fun i : rows => i.val)).filter (fun c => (cellVertices c).card = b),
    cellActivity V (fun i : cols => i.val) (fun c => w (cellVertices c).card) c

omit [DecidableEq X] in
private theorem fibre_choose {b : ℕ} (rows : Finset (Finset X)) (cap : ∀ D ∈ rows, D.card ≤ b) :
    (∑ i : rows, (i.val.card.choose b:ℝ)) = (topBlocks rows b).card := by
  have eq (i : rows) : (i.val.card.choose b:ℝ) = if i.val.card = b then 1 else 0 := by
    by_cases h : i.val.card = b
    · rw [h,Nat.choose_self,Nat.cast_one,ite_eq_left rfl]
    · have hb : i.val.card < b := lt_of_le_of_ne (cap _ i.property) h
      rw [Nat.choose_eq_zero_of_lt hb,Nat.cast_zero,ite_eq_right h]
  rw [sum_congr rfl (fun i _ => eq i),← attach_eq_univ]
  rw [sum_attach rows (fun D => if D.card = b then (1:ℝ) else 0)]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

omit [DecidableEq X] in
private theorem fibre_desc {b : ℕ} (cols : Finset (Finset X)) (cap : ∀ D ∈ cols, D.card ≤ b) :
    (∑ j : cols, (j.val.card.descFactorial b:ℝ)) = (b.factorial:ℝ)*(topBlocks cols b).card := by
  simp only [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,← mul_sum,fibre_choose cols cap]

theorem topActivity_eq {V : Finset X} (rows cols : Finset (Finset X)) {b : ℕ} (hb : 2 ≤ b)
    (sub : ∀ D ∈ rows, D ⊆ V)
    (rCap : ∀ D ∈ rows, D.card ≤ b) (cCap : ∀ D ∈ cols, D.card ≤ b) (w : ℕ → ℝ) :
    topActivity V rows cols b w =
      w b*((V.card:ℝ)⁻¹)^b*(topBlocks rows b).card*((b.factorial:ℝ)*(topBlocks cols b).card) := by
  unfold topActivity
  rw [cellActivity_sum_size V (fun i : rows => i.val) (fun i : cols => i.val) w hb]
  have e (i : rows) : i.val ∩ V = i.val := inter_eq_left.mpr (sub _ i.property)
  simp_rw [e,fibre_choose rows rCap,fibre_desc cols cCap]

theorem topActivity_product_le_general {V : Finset X} (rows cols : Finset (Finset X)) {b : ℕ} (hb : 2 ≤ b)
    (hv : b ≤ V.card) (sub : ∀ D ∈ rows, D ⊆ V)
    (rCap : ∀ D ∈ rows, D.card ≤ b) (cCap : ∀ D ∈ cols, D.card ≤ b) {β : ℝ} :
    topActivity V rows cols b (fun j => exp (2*β)*(2:ℝ)^(j.choose 2)-1) ≤
      exp (2*β)*(((topBlocks rows b).card:ℝ)*(topBlocks cols b).card/expected V.card b) := by
  rw [topActivity_eq rows cols hb sub rCap cCap]
  have dn : 0 < (V.card.descFactorial b:ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hv
  have e : ((V.card:ℝ)⁻¹)^b ≤ (V.card.descFactorial b:ℝ)⁻¹ := by
    rw [inv_pow]
    exact inv_anti₀ dn (by exact_mod_cast V.card.descFactorial_le_pow b)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (sub_le_self _ zero_le_one) e (by positivity) (by positivity))
    (by positivity)) (by positivity)).trans_eq ?_
  unfold expected
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  have C : (V.card.choose b:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hv).ne'
  field_simp [C]

theorem topActivity_product_le {V : Finset X} (rows cols : Finset (Finset X)) {b : ℕ} (hb : 2 ≤ b)
    (hv : b ≤ V.card) (sub : ∀ D ∈ rows, D ⊆ V)
    (rCap : ∀ D ∈ rows, D.card ≤ b) (cCap : ∀ D ∈ cols, D.card ≤ b)
    (same : (topBlocks rows b).card = (topBlocks cols b).card) {β : ℝ} :
    topActivity V rows cols b (fun j => exp (2*β)*(2:ℝ)^(j.choose 2)-1) ≤
      exp (2*β)*topPoissonMean V.card (topBlocks rows b).card b := by
  have h := topActivity_product_le_general rows cols hb hv sub rCap cCap (β:=β)
  rw [← same] at h
  rw [topPoissonMean_expected,pow_two]
  exact h

end Response.Zigzag.Replica.FibreRepair
