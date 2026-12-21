module

public import SATNullVarianceData
public import SATVariancePrice
@[expose] public section

/-! The selected prior and checked prices pay for every retained weighted variance. -/

noncomputable section
namespace Response.SATSign
open Finset MeasureTheory
open Response.ER (UnitInterval)
open Response.SAT
open SATModel.Boundary (in_box)
open SATModel.Field.Mesh (left right order anchors)
local notation "P" => SATModel.Boundary.prior

private def nullMomentLo (j : ℕ) : ℤ := if j=0 then nullVarianceScale else (left (j-1):ℤ)
private def nullMomentHi (j : ℕ) : ℤ := if j=0 then nullVarianceScale else (right (j-1):ℤ)

private theorem consecutiveOrders (j : Fin 12) : order j.val = j.val+1 := by
  fin_cases j <;> decide +kernel

private theorem nullMomentBox (j : ℕ) (hj : j ≤ 12) :
    (nullMomentLo j:ℝ) ≤ (nullVarianceScale:ℝ)*lawMoment P j ∧
      (nullVarianceScale:ℝ)*lawMoment P j ≤ (nullMomentHi j:ℝ) := by
  cases j with
  | zero =>
    have h0 : lawMoment P 0 = 1 := by simp [lawMoment]
    simp [nullMomentLo, nullMomentHi, h0]
  | succ j =>
    have h := anchors in_box j
    rw [consecutiveOrders (⟨j, by omega⟩ : Fin 12)] at h
    simp only [nullMomentLo, nullMomentHi, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one,
      Int.cast_natCast, nullVarianceScale, Int.cast_pow, Int.cast_ofNat]
    exact h

private def varianceMomentBill (t : Fin 11) : ℤ :=
  ∑ j ∈ range 13, nullVarianceUnits t j *
    (if 0 ≤ nullVarianceUnits t j then nullMomentHi j else nullMomentLo j)

/-- Upward rounding preserves the exact variance cap at scale 10^10. -/
def nullVarianceUpperUnits (t : Fin 11) : ℤ :=
  ceilDiv (varianceMomentBill t+nullVarianceMultiplier t*477400000) nullVarianceScale

private theorem readout_mean_bound (t : Fin 11) :
    (∫ x, nullVariancePrice t x ∂SATModel.Boundary.prior.toMeasure) ≤
      (varianceMomentBill t:ℝ)/(nullVarianceScale:ℝ)^2 := by
  have hS : 0 < (nullVarianceScale:ℝ) := by norm_num [nullVarianceScale]
  have hi (j : ℕ) : Integrable (fun x : UnitInterval => (nullVarianceUnits t j:ℝ)*x.val^j)
      SATModel.Boundary.prior.toMeasure :=
    compact_int (by fun_prop)
  have hT (j : ℕ) (hj : j ∈ range 13) :
      (nullVarianceUnits t j:ℝ)*((nullVarianceScale:ℝ)*lawMoment P j) ≤
        (nullVarianceUnits t j:ℝ)*((if 0 ≤ nullVarianceUnits t j then nullMomentHi j else nullMomentLo j : ℤ):ℝ) := by
    have h := nullMomentBox j (by have := mem_range.mp hj; omega)
    split_ifs with hsgn
    · exact mul_le_mul_of_nonneg_left h.2 (by exact_mod_cast hsgn)
    · exact mul_le_mul_of_nonpos_left h.1 (by exact_mod_cast le_of_not_ge hsgn)
  have hB := sum_le_sum (s:=range 13) hT
  have hBill : (varianceMomentBill t:ℝ) =
      ∑ j ∈ range 13, (nullVarianceUnits t j:ℝ)*
        ((if 0 ≤ nullVarianceUnits t j then nullMomentHi j else nullMomentLo j : ℤ):ℝ) := by
    unfold varianceMomentBill
    push_cast
    rfl
  rw [← hBill] at hB
  have hC : (∑ j ∈ range 13, (nullVarianceUnits t j:ℝ)*((nullVarianceScale:ℝ)*lawMoment P j)) =
      (∑ j ∈ range 13, (nullVarianceUnits t j:ℝ)*lawMoment P j)*(nullVarianceScale:ℝ) := by
    rw [sum_mul]
    exact sum_congr rfl fun j _=>by ring
  rw [hC] at hB
  unfold nullVariancePrice nullPolynomial
  rw [integral_div, integral_finsetSum _ (fun j _=>hi j)]
  simp only [integral_const_mul]
  change (∑ j ∈ range 13, (nullVarianceUnits t j:ℝ)*lawMoment P j)/(nullVarianceScale:ℝ) ≤ _
  apply (div_le_div_iff₀ hS (sq_pos_of_pos hS)).mpr
  calc
    _ = ((∑ j ∈ range 13, (nullVarianceUnits t j:ℝ)*lawMoment P j)*(nullVarianceScale:ℝ))*
        (nullVarianceScale:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hB hS.le

theorem selected_null_weighted_variance {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hM : mixed ν 2 0 ≤ 0.315) (t : Fin 11) :
    mixed ν 2 t.val-lawMoment P (t.val+2) ≤ (nullVarianceUpperUnits t:ℝ)/nullVarianceScale := by
  have hS : 0 < (nullVarianceScale:ℝ) := by norm_num [nullVarianceScale]
  have hSℤ : 0 < nullVarianceScale := by exact_mod_cast hS
  have hpos : 0 ≤ nullVarianceSlope t :=
    div_nonneg (by exact_mod_cast nullVarianceMultiplier_nonneg t) hS.le
  have hv := calibrated_variance_price hcal t.val (nullVarianceSlope t) (nullVariancePrice t)
    (nullVariancePrice_continuous t) (fun x => (nullVariancePrice_verified t x).1)
    (fun x => (nullVariancePrice_verified t x).2)
  have hLow := (nullMomentBox 2 (by omega)).1
  have hLoData : (nullMomentLo 2:ℝ) = 2672612650 := by
    norm_num [nullMomentLo, left, SATModel.Field.Mesh.slot, orbitRows]
  rw [hLoData] at hLow
  have hΔ : mixed ν 2 0-lawMoment P 2 ≤ 0.04774 := by
    norm_num [nullVarianceScale] at hLow
    linarith only [hM, hLow]
  have hb := add_le_add (readout_mean_bound t) (mul_le_mul_of_nonneg_left hΔ hpos)
  refine (hv.trans hb).trans ((le_div_iff₀ hS).mpr ?_)
  unfold nullVarianceUpperUnits nullVarianceSlope
  refine le_trans ?_ (div_le_ceil _ hSℤ)
  push_cast
  field_simp [hS.ne']
  norm_num [nullVarianceScale]
  ring_nf
  exact le_rfl

def nullVarianceGapUnits (t : Fin 11) : ℤ :=
  max 0 (nullMomentLo (t.val+1)-nullMomentHi (t.val+2)-nullVarianceUpperUnits t)

def nullVarianceMassUnits (t : Fin 11) : ℤ := nullMomentHi t.val-nullMomentLo (t.val+1)

private theorem actualMassSeparation (t : Fin 11) : nullMomentHi (t.val+1) < nullMomentLo t.val := by
  fin_cases t <;> decide +kernel

/-- All eleven checked records instantiate the mixed-moment decrement
bound for the actual selected channel. -/
theorem selected_null_mixed_moments {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hM : mixed ν 2 0 ≤ 0.315) (t : Fin 11) (n : ℕ) :
    mixed ν (n+1) t.val ≤ lawMoment P (t.val+1)-
      (∑ j ∈ range n, ((nullVarianceGapUnits t:ℝ)/nullVarianceScale)^(j+1)/
        ((nullVarianceMassUnits t:ℝ)/nullVarianceScale)^j) := by
  have hS : 0 < (nullVarianceScale:ℝ) := by norm_num [nullVarianceScale]
  have ht := t.isLt
  obtain ⟨hl, hu⟩ := nullMomentBox t.val (by omega)
  obtain ⟨hl', hu'⟩ := nullMomentBox (t.val+1) (by omega)
  have hU := (nullMomentBox (t.val+2) (by omega)).2
  have hSep : ((nullMomentHi (t.val+1):ℤ):ℝ) < (nullMomentLo t.val:ℝ) := by
    exact_mod_cast actualMassSeparation t
  have hM' : 0 < lawMoment P t.val-lawMoment P (t.val+1) := by
    apply (mul_pos_iff_of_pos_right hS).mp
    nlinarith only [hl, hu', hSep]
  have hV := (le_div_iff₀ hS).mp (selected_null_weighted_variance hcal hM t)
  have hz : 0 ≤ lawMoment P (t.val+1)-mixed ν 2 t.val :=
    sub_nonneg.mpr ((Shape.mixed_anti ν t.val (by omega : 1 ≤ 2)).trans_eq (Shape.mean hcal _))
  refine mixed_posterior_envelope hcal t.val n ?_ ?_ hM' ?_
  · have hgap : 0 ≤ nullVarianceGapUnits t := le_max_left 0 _
    exact div_nonneg (by exact_mod_cast hgap) hS.le
  · apply (div_le_iff₀ hS).mpr
    unfold nullVarianceGapUnits
    push_cast
    apply max_le (mul_nonneg hz hS.le)
    nlinarith only [hl', hU, hV]
  · unfold nullVarianceMassUnits
    apply (le_div_iff₀ hS).mpr
    push_cast
    nlinarith only [hu, hl']

end Response.SATSign
