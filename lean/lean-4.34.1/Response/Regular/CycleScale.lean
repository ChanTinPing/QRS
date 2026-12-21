module

public import Response.Regular.Sockets
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
@[expose] public section

open Filter
noncomputable section
namespace Response.Regular

theorem pairing_scale {d : ℝ} (hd : 0 < d) (i : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ) * (d*n - (2*i+1))⁻¹) atTop (nhds d⁻¹) := by
  have h := (tendsto_const_nhds (x:=d)).sub (tendsto_const_nhds
    (x:= (2*i+1:ℝ)) |>.mul (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))))
  simp only [mul_zero, sub_zero] at h
  refine (h.inv₀ hd.ne').congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_apply,← div_eq_mul_inv]
  rw [show d - (2*(i:ℝ)+1)/n = (d*n-(2*i+1))/n by field_simp,inv_div]

def prescribedMass (d : ℝ) (e n : ℕ) :=
  ∏ i ∈ Finset.range e, (d*n - (2*i+1))⁻¹

theorem prescribed_limit {d : ℝ} (hd : 0 < d) (e : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^e * prescribedMass d e n) atTop (nhds (d⁻¹^e)) := by
  have h := tendsto_finsetProd (f := fun (i : ℕ) (n : ℕ) => (n:ℝ) * (d*n - (2*i+1))⁻¹)
    (Finset.range e) (fun i _ => pairing_scale hd i)
  simpa [Finset.prod_mul_distrib,prescribedMass] using h

/-- A prescription on fewer vertices than edges is negligible. -/
theorem overlap_limit {d : ℝ} (hd : 0 < d) {v e : ℕ} (hv : v < e) :
    Tendsto (fun n : ℕ => (n:ℝ)^v * prescribedMass d e n) atTop (nhds 0) := by
  have h := (prescribed_limit hd e).mul
    (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (show e-v ≠ 0 by omega)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply]
  rw [show (n:ℝ)^e = (n:ℝ)^v * (n:ℝ)^(e-v) by rw [← pow_add,Nat.add_sub_of_le hv.le]]
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  field_simp

def fresh (j n : ℕ) := ∏ i ∈ Finset.range j, ((n:ℝ)-i)

theorem cycle_limit {d : ℝ} (hd : 0 < d) (j : ℕ) :
    Tendsto (fun n => fresh j n * (d*(d-1))^j / (2*j) * prescribedMass d j n)
      atTop (nhds ((d-1)^j/(2*j))) := by
  have aux (i : ℕ) : Tendsto (fun n : ℕ => ((n:ℝ)-i)*(d*n-(2*i+1))⁻¹) atTop (nhds d⁻¹) := by
    have h := (tendsto_const_nhds (x:=(1:ℝ))).sub
      ((tendsto_const_nhds (x:=(i:ℝ))).mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
    rw [mul_zero,sub_zero] at h
    have hh := h.mul (pairing_scale hd i)
    rw [one_mul] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have pos : (0:ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp_apply]
    field_simp
  have prod := tendsto_finsetProd (f := fun (i : ℕ) (n:ℕ) => ((n:ℝ)-i)*(d*n-(2*i+1))⁻¹)
    (Finset.range j) (fun i _ => aux i)
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at prod
  have h := (prod.mul_const ((d*(d-1))^j)).div_const (2*j:ℝ)
  rw [← mul_pow,← mul_assoc,inv_mul_cancel₀ hd.ne',one_mul] at h
  exact h.congr fun n => by unfold fresh prescribedMass; ring

end Response.Regular
