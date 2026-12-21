module

public import Response.Observation.Delta
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section
open Filter Finset Real
open scoped Topology
noncomputable section
namespace Response.Observation

def coeff (s : ℕ) := 1 / (((s:ℝ)+2)*(s+1))

theorem log_series {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun s : ℕ => coeff s * z^(s+2)) (logCost (1-z) + z) := by
  rcases hz.2.eq_or_lt with he|hl
  · subst z
    simp only [one_pow,mul_one,sub_self,logCost,zero_mul,zero_add]
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => by unfold coeff; positivity) _).mpr
    have ha : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hh := (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ha)
    rw [sub_zero] at hh
    have hx (i : ℕ) : coeff i = 1/((i:ℝ)+1)-1/((↑(i+1):ℝ)+1) := by
      rw [coeff,Nat.cast_add,Nat.cast_one]
      field_simp
      ring
    apply hh.congr
    intro n
    simp only [hx,sum_range_sub',Nat.cast_zero,zero_add,div_one]
  have hh := Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_nonneg hz.1]; exact hl)
  have ht := (hasSum_nat_add_iff' 1).mpr hh
  convert (hh.mul_left z).sub ht using 1
  · funext s
    simp only [Nat.cast_add,Nat.cast_one,pow_succ,coeff]
    field_simp
    ring
  simp [logCost]
  ring
end Response.Observation
