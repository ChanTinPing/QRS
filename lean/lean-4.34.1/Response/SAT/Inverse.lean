module

public import Response.SAT.Positive
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open ER (UnitInterval Law)

def reciprocal (x : UnitInterval) := x.val⁻¹
theorem reciprocal_meas : Measurable reciprocal := by unfold reciprocal; fun_prop

def inverseMean (ρ : Law) := ∫ x, reciprocal x ∂ρ.toMeasure
def safe (ρ : Law) :=
  (∀ᵐ x ∂ρ.toMeasure, 0 < x.val) ∧ Integrable reciprocal ρ.toMeasure

variable {ρ σ : Law}

theorem safe.mult_push (ha : safe ρ) (hb : safe σ) :
    safe (pushScalar mult_cont ρ σ) := by
  refine ⟨push_pos mult_cont ((Measure.quasiMeasurePreserving_fst.ae ha.1).and
      (Measure.quasiMeasurePreserving_snd.ae hb.1) |>.mono (fun _ h => mul_pos h.1 h.2)),?_⟩
  change Integrable reciprocal ((independent ρ σ).map (Function.uncurry mult))
  apply (integrable_map_measure reciprocal_meas.aestronglyMeasurable
    mult_cont.measurable.aemeasurable).mpr
  simpa only [independent,Function.comp_def,Function.uncurry,mult,reciprocal,mul_inv] using
    ha.2.mul_prod hb.2

theorem inverseMean_mul (ρ σ : Law) :
    inverseMean (pushScalar mult_cont ρ σ) = inverseMean ρ * inverseMean σ := by
  have he : (pushScalar mult_cont ρ σ).toMeasure =
    (independent ρ σ).map (Function.uncurry mult) := rfl
  unfold inverseMean
  rw [he,integral_map mult_cont.measurable.aemeasurable reciprocal_meas.aestronglyMeasurable]
  simp only [Function.uncurry,mult,reciprocal,mul_inv]
  exact integral_prod_mul reciprocal reciprocal

theorem Regular.avoid_safe (hr : Regular ρ) : safe (pushScalar avoid_cont ρ ρ) := by
  have hx : ∀ᵐ x ∂independent ρ ρ, x.1.val < 1 := Measure.quasiMeasurePreserving_fst.ae hr.1
  refine ⟨push_pos avoid_cont (hx.mono fun p h =>
    sub_pos.mpr ((mul_le_of_le_one_right p.1.property.1 p.2.property.2).trans_lt h)),?_⟩
  change Integrable reciprocal ((independent ρ ρ).map (Function.uncurry avoid))
  apply (integrable_map_measure reciprocal_meas.aestronglyMeasurable
    avoid_cont.measurable.aemeasurable).mpr
  apply (hr.2.comp_fst ρ.toMeasure).mono' (reciprocal_meas.comp avoid_cont.measurable).aestronglyMeasurable
  filter_upwards [hx] with p hp
  change ‖(1-p.1.val*p.2.val)⁻¹‖ ≤ (1-p.1.val)⁻¹
  have he := sub_le_sub_left (mul_le_of_le_one_right p.1.property.1 p.2.property.2) (1:ℝ)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr ((sub_pos.mpr hp).le.trans he))]
  simpa using one_div_le_one_div_of_le (sub_pos.mpr hp) he

theorem Regular.safe_branch (hr : Regular ρ) (j : ℕ) : safe (priorBranch ρ j) := by
  induction j with
  | zero => exact ⟨branch_pos hr 0,integrable_dirac (by simp)⟩
  | succ j ih => exact ih.mult_push hr.avoid_safe

theorem inverseMean_branch (ρ : Law) (j : ℕ) :
    inverseMean (priorBranch ρ j) = (inverseMean (pushScalar avoid_cont ρ ρ))^j := by
  induction j with
  | zero => simp [priorBranch,inverseMean,reciprocal,fullValue]
  | succ j ih => rw [priorBranch,inverseMean_mul,ih,pow_succ]

theorem Regular.safe_arm (hr : Regular ρ) (d : ℝ) : safe (armPrior d ρ) := by
  let r := max d 0
  have hr0 : 0 ≤ r := le_max_right _ _
  have he : (armPrior d ρ).toMeasure = Measure.sum (fun j =>
      ENNReal.ofReal (ER.poissonMass r j) • (priorBranch ρ j).toMeasure) := rfl
  unfold safe
  rw [he]
  refine ⟨Measure.ae_sum_iff.mpr fun j => Measure.ae_smul_measure (branch_pos hr j) _,
    integrable_sum_measure (fun j => (hr.safe_branch j).2.smul_measure ENNReal.ofReal_ne_top) ?_⟩
  let a := inverseMean (pushScalar avoid_cont ρ ρ)
  have hs := (NormedSpace.expSeries_div_hasSum_exp (r*a)).mul_left (exp (-r))
  apply hs.summable.congr
  intro j
  rw [integral_smul_measure,ENNReal.toReal_ofReal (ER.mass_nonneg hr0 _)]
  have hn (x : UnitInterval) : ‖reciprocal x‖ = reciprocal x :=
    Real.norm_of_nonneg (inv_nonneg.mpr x.property.1)
  simp only [hn,smul_eq_mul]
  change exp (-r) * ((r*a)^j/(j.factorial : ℝ)) =
    ER.poissonMass r j * inverseMean (priorBranch ρ j)
  rw [inverseMean_branch,ER.poissonMass,mul_pow]
  dsimp [a]
  ring
end Response.SAT
#print axioms Response.SAT.Regular.safe_arm
