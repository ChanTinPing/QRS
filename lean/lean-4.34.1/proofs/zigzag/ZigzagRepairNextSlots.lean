module

public import ZigzagRepairNextOccupancy
public import ZigzagFixedCellTail
@[expose] public section

/-! Uniform residual slot estimates after fixing the common classes.
Very small residual sets will be treated without a slot estimate. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness
open Filter

structure SlotScale (b m : ℕ) (D : ℝ) : Prop where
  one : 1 ≤ D
  mpos : 2 ≤ m
  short : 1000*m ≤ b
  rate : exp 2 * (b:ℝ)^2 ≤ D
  dyad : (2:ℝ)^m ≤ D

variable {x y j m : ℕ} {D : ℝ}

set_option maxRecDepth 4096 in
theorem slot_window {u b : ℕ → ℕ} {a : ℝ} (h : Peak u b a) :
    ∀ᶠ i in atTop, SlotScale (b i) (b i / 1000) ((u i:ℝ)^((1:ℝ)/40)) := by
  have H := (OrderAt.base h.large).power (1/40)
  filter_upwards [h.big.eventually (eventually_ge_atTop (2000:ℝ)),
    (OrderAt.fixed h.large zero_lt_one).smaller H h.large (by norm_num),
    ((OrderAt.fixed h.large (exp_pos 2)).mul (h.small.nat 2)).smaller H h.large (by norm_num),
    h.dyadic.smaller (H.nat 82) h.large (by norm_num)] with i hi h₁ h₂ h₃
  have bp : 2000 ≤ b i := by exact_mod_cast hi
  refine ⟨h₁.le,by omega,by omega,h₂.le,?_⟩
  apply le_of_pow_le_pow_left₀ (by decide : (82:ℕ) ≠ 0) (by positivity)
  rw [← pow_mul]
  exact (pow_le_pow_right₀ (by norm_num) (by omega : b i/1000*82 ≤ b i)).trans h₃.le

theorem SlotScale.tiny (s : SlotScale b m D) : (m:ℝ) ≤ D := by
  have h : m ≤ b^2 := by nlinarith [s.short,s.mpos]
  exact (show (m:ℝ) ≤ (b:ℝ)^2 by exact_mod_cast h).trans
    ((le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 2))).trans s.rate)

theorem SlotScale.cell (s : SlotScale b m D) (hy : D^2 ≤ y) (hj : 2 ≤ j) (hm : j ≤ m) :
    (2*(y:ℝ))^2 * (b:ℝ)^j *
      ((2:ℝ)^(j.choose 2) * (b:ℝ)^j * (((y:ℝ)⁻¹)*exp 2)^j) ≤ 4*D^4 := by
  have dp := zero_lt_one.trans_le s.one
  have yp : 0 < (y:ℝ) := (by positivity : 0 < D^2).trans_le hy
  have q : (2:ℝ)^(j.choose 2) ≤ D^j := by
    have h : j.choose 2 ≤ m*j := (Nat.choose_le_pow _ _).trans
      (by rw [pow_two]; exact Nat.mul_le_mul_right _ hm)
    exact (pow_le_pow_right₀ (by norm_num) h).trans (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) s.dyad j)
  have u : D * (exp 2 * (b:ℝ)^2) * (y:ℝ)⁻¹ ≤ D^2 / y := by
    rw [← div_eq_mul_inv,sq D]
    gcongr
    exact s.rate
  calc
    _ ≤ (2*(y:ℝ))^2 * (b:ℝ)^j * (D^j * (b:ℝ)^j * (((y:ℝ)⁻¹)*exp 2)^j) := by gcongr
    _ = (2*(y:ℝ))^2 * (D * (exp 2 * (b:ℝ)^2) * (y:ℝ)⁻¹)^j := by simp only [mul_pow]; ring
    _ ≤ (2*(y:ℝ))^2 * (D^2 / y)^2 := by
      refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) u _).trans ?_) (by positivity)
      exact pow_le_pow_of_le_one (by positivity) ((div_le_one yp).mpr hy) hj
    _ = _ := by field_simp; ring

end Witness

end Response.Zigzag.Replica.FibreRepair
