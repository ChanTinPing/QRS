module

public import Response.SATModel.Interior
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh

-- The largest slot index in the exact sample table is 609.
set_option exponentiation.threshold 609
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

theorem surrogate_precise : moment surrogate 1 ≤ 0.3091 := by
  have hm := (quoted_pos small small_mass (hl:=small_pos) 1).2
  have um : (quote small 31 32:ℝ) ≤ 309*10^21 := by
    exact_mod_cast (show quote small 31 32 ≤ 309*10^21 by decide +kernel)
  norm_num at hm
  unfold surrogate;linarith only [hm,um]

theorem surrogate_mean : moment surrogate 1 ≤ 0.31 :=
  surrogate_precise.trans (by norm_num)

variable {d : ℝ} {P : Law}
theorem uniform_arm (he : Accurate) (hd : d ∈ Rates) (hp : P ∈ Box) :
    Alive (arm d (warning P)) ∧ moment (arm d (warning P)) 1 ≤ 0.31 ∧
    ‖spectrum (arm d (warning P)) - spectrum surrogate‖ ≤ 0.0000071 := by
  have hu := rates_band hd
  have hh := (pad_pos hu).le
  have h₀ := alive_warning hp.2.1
  have h₁ := h₀.compound hh
  have hf : ‖spectrum (arm d (adjusted d))-spectrum surrogate‖ ≤ 0.00000000000002 :=
    by rw [arm_adjust hd]; exact he
  have ha : ‖spectrum (arm d (warning P))-spectrum surrogate‖ ≤ 0.0000071 := by
    have hb := (norm_sub_le_norm_sub_add_norm_sub _ (spectrum trial) _).trans
      (add_le_add (interior P hp) ((norm_sub_rev _ _).le.trans (ramp_cost hd)))
    have hz := (arm_near h₀ (adjusted_alive d) hh).trans
      (mul_le_mul hu.2 hb (norm_nonneg _) (by norm_num))
    exact (norm_sub_le_norm_sub_add_norm_sub _ (spectrum (arm d (adjusted d))) _).trans
      ((add_le_add hz hf).trans (by norm_num))
  refine ⟨h₁,?_,ha⟩
  have hc := (lp.norm_apply_le_norm (by norm_num)
    (spectrum (arm d (warning P))-spectrum surrogate) 0).trans ha
  have hc' : |coord (spectrum surrogate) 0 - coord (spectrum (arm d (warning P))) 0| ≤
      0.0000071 := by
    rw [abs_sub_comm,←coord_sub,coord]
    simpa only [Nat.cast_zero,zero_add,Real.sqrt_one,mul_one,Real.norm_eq_abs] using hc
  linarith only [(abs_le.mp hc').2,(spectrum_head h₁).1,(spectrum_head surrogate_alive).1,
    surrogate_precise]

#print axioms uniform_arm
end Response.SATModel.Field.Mesh
