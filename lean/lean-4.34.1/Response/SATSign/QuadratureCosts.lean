module

public import Response.SATSign.MeshBase
public import Response.SATSign.PriorPowers
@[expose] public section

namespace Response.SATSign
set_option exponentiation.threshold 512
open MeasureTheory Finset
open Response.ER (Law UnitInterval)

theorem pairMoment_antitone (ρ : Law) : Antitone (pairMoment ρ) := by
  intro i j h
  apply integral_mono
  · exact Response.SAT.compact_int (by unfold Response.SAT.stay; fun_prop)
  · exact Response.SAT.compact_int (by unfold Response.SAT.stay; fun_prop)
  · intro p
    exact pow_le_pow_of_le_one (Response.SAT.stay_mem p).1 (Response.SAT.stay_mem p).2 h

theorem quartic_pairMoment (ρ : Law) :
    pairMoment ρ 4 =
      1 - 4*(lawMoment ρ 1)^2 + 6*(lawMoment ρ 2)^2 -
        4*(lawMoment ρ 3)^2 + (lawMoment ρ 4)^2 := by
  rw [pairMoment_formula]
  norm_num [sum_range_succ,Nat.choose]
  have h : lawMoment ρ 0 = 1 := by simp [lawMoment]
  rw [h,one_pow]
  ring

/-- The 32-mode cutoff pays the fourth power, not an unproved uniform
approximation to the sixteenth moment. -/
theorem mode_factor_le {rate : ℝ} (hd : 0 ≤ rate) (ρ : Law) :
    (lawMoment (Response.SAT.armPrior rate ρ) 16)^2 ≤
      Real.exp (-2*rate*(4*(lawMoment ρ 1)^2 - 6*(lawMoment ρ 2)^2+
        4*(lawMoment ρ 3)^2 - (lawMoment ρ 4)^2)) := by
  rw [armPrior_power hd,← Real.exp_natCast_mul]
  apply Real.exp_le_exp.mpr
  have hh := pairMoment_antitone ρ (show 4≤16 by decide)
  rw [quartic_pairMoment] at hh
  have hM := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*rate by positivity)
  norm_num
  linarith

def aliasExpArg : ℤ := (8*piMesh.lo*orbitScale)/meshScale

def aliasDen : ℤ := (expEnclosure aliasExpArg).lo-orbitScale

def aliasCeiling : ℤ := ceilDiv (7*orbitScale*orbitScale) aliasDen

set_option exponentiation.threshold 512 in
theorem alias_exp_checked : |aliasExpArg| ≤ 32*orbitScale ∧ 0 < aliasDen := by
  decide +kernel

theorem aliasCeiling_sound : 7/(Real.exp (8*Real.pi)-1) ≤ (aliasCeiling:ℝ)/(orbitScale:ℝ) := by
  have hp := (piGrid_sound meshScale (by decide)).1
  change (piMesh.lo:ℝ) ≤ (meshScale:ℝ)*Real.pi at hp
  have hd : (0:ℤ) < orbitScale := by decide
  have hd' : (0:ℝ) < (orbitScale:ℝ) := by exact_mod_cast hd
  have hw : (0:ℤ) < meshScale := by decide
  have hw' : (0:ℝ) < (meshScale:ℝ) := by exact_mod_cast hw
  have hl := floor_le_div (8*piMesh.lo*orbitScale) hw
  have hu : (aliasExpArg : ℝ) ≤ (orbitScale:ℝ)*(8*Real.pi) := by
    refine hl.trans ((div_le_iff₀ hw').2 ?_)
    push_cast
    have h1 := mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ 8*(orbitScale:ℝ) by positivity)
    linarith
  have ht : (aliasExpArg:ℝ)/(orbitScale:ℝ) ≤ 8*Real.pi := by
    apply (div_le_iff₀ hd').2
    linarith only [hu,mul_comm (orbitScale:ℝ) (8*Real.pi)]
  have hf := (expEnclosure_sound aliasExpArg alias_exp_checked.1).1
  have hE := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) hd'.le
  have hD : (aliasDen : ℝ) ≤ (orbitScale : ℝ)*(Real.exp (8*Real.pi)-1) := by
    unfold aliasDen
    push_cast
    linarith
  have hpos : (0:ℝ) < (aliasDen:ℝ) := by exact_mod_cast alias_exp_checked.2
  have hpos' := hpos.trans_le hD
  have hEpos := pos_of_mul_pos_right hpos' hd'.le
  have hc := div_le_ceil (7*orbitScale*orbitScale) alias_exp_checked.2
  apply (le_div_iff₀ hd').2
  refine le_trans ?_ hc
  push_cast
  have h1 := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 7*(orbitScale:ℝ)*(orbitScale:ℝ) by positivity) hpos hD
  calc
    _ = 7*(orbitScale:ℝ)*(orbitScale:ℝ)/((orbitScale:ℝ)*(Real.exp (8*Real.pi)-1)) := by
      field_simp [hd'.ne',hEpos.ne']
    _ ≤ _ := h1

end Response.SATSign
