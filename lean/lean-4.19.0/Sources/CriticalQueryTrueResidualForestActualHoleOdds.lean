module

public import CriticalQueryTrueResidualForestChordLocalOdds
public import CriticalQueryTrueResidualForestGuardedEnergy
public import CriticalQueryTrueResidualForestNormalizerCount
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section

/-- Passing the actual hole density to Bernoulli odds costs only its
relative error; the two denominators are paid exactly, not as a full
nonedge perturbation on the switch footprint. -/
theorem forest_physical_hole_odds_error (p u δ : ℝ)
    (hp : 0<p) (hp4 : p≤1/4) (hδ : 0≤δ) (hδ2 : δ≤1/2)
    (hu : |u-p|≤p*δ) :
    0<u ∧ u<1 ∧ |Real.log ((u/(1-u))/(p/(1-p)))|≤4*δ := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hu
  have huPos : 0<u := by nlinarith [mul_le_mul_of_nonneg_left hδ2 hp.le]
  have hu4 : u≤3/8 := by nlinarith [mul_le_mul_of_nonneg_left hδ2 hp.le]
  have huOne : u<1 := by linarith
  have hpOne : p<1 := by linarith
  have h₁ : 1/2≤u/p := by
    apply (le_div_iff₀ hp).mpr
    nlinarith [mul_le_mul_of_nonneg_left hδ2 hp.le]
  have h₂ : 1/2≤(1-p)/(1-u) := by
    apply (le_div_iff₀ (sub_pos.mpr huOne)).mpr
    linarith
  have hA : |u/p-1|≤δ := by
    rw [show u/p-1=(u-p)/p by field_simp,abs_div,abs_of_pos hp,
      div_le_iff₀ hp]
    simpa only [mul_comm] using hu
  have hB : |(1-p)/(1-u)-1|≤δ := by
    rw [show (1-p)/(1-u)-1=(u-p)/(1-u) by
      apply (eq_div_iff (sub_pos.mpr huOne).ne').mpr
      rw [sub_mul,div_mul_cancel₀ _ (sub_pos.mpr huOne).ne',one_mul]
      ring,
      abs_div,abs_of_pos (sub_pos.mpr huOne),div_le_iff₀ (sub_pos.mpr huOne)]
    rw [mul_comm δ (1-u)]
    refine hu.trans (mul_le_mul_of_nonneg_right ?_ hδ)
    linarith
  refine ⟨huPos,huOne,?_⟩
  rw [show (u/(1-u))/(p/(1-p))=(u/p)*((1-p)/(1-u)) by
    field_simp [hp.ne', (sub_pos.mpr hpOne).ne', (sub_pos.mpr huOne).ne']; ring]
  rw [Real.log_mul (div_pos huPos hp).ne' (div_pos (sub_pos.mpr hpOne) (sub_pos.mpr huOne)).ne']
  exact (abs_add_le _ _).trans ((add_le_add
    ((forest_log_near_one _ h₁).trans (mul_le_mul_of_nonneg_left hA (by norm_num)))
    ((forest_log_near_one _ h₂).trans (mul_le_mul_of_nonneg_left hB (by norm_num)))).trans_eq (by ring))

end
end JSP960.CriticalQuery.FixedSample

