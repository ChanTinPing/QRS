module

public import SATReversePoissonMoment
public import SATEnergyBareWindowProjective
@[expose] public section

/-! The only atom that appears in the extra inverse-origin derivative
budget is the true atom at zero in the selected fixed law. Its exact
mass is the probability of no fertile opposite-sign clause. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open Set MeasureTheory ProbabilityTheory Filter Finset Response.ER Real
open Response.SATModel.EnergyBridge Response.SATModel

namespace Response.SATModel.ReverseReport

theorem counted_prod_mean {A : Type} [MeasurableSpace A] (ν : ProbabilityMeasure A)
    {g : A → ℝ} (hg : Measurable g) (hi : Integrable g ν.toMeasure) (h0 : ∀ x,0 ≤ g x)
    {d : ℝ} (hd : 0 ≤ d) :
    (∫ x,armProd g x ∂(countedPoisson d ν).toMeasure) =
      Real.exp (d*((∫ a,g a ∂ν.toMeasure)-1)) := by
  let t := ∫ a, g a ∂ν.toMeasure
  let μ (k : ℕ) := (arityLayer ν k).toMeasure
  have ht : 0≤t := integral_nonneg h0
  have hI (k : ℕ) : ∫ x,armProd g x ∂μ k = t^k := by
    change (∫ x,armProd g x ∂Measure.map (Sigma.mk k) (piReport ν.toMeasure k)) = _
    rw [integral_map (measurable_sigma_mk_of k).aemeasurable (armProd_measurable hg).aestronglyMeasurable]
    change (∫ x : Fin k → A,∏ i,g (x i) ∂Measure.pi (fun _ => ν.toMeasure)) = _
    rw [integral_fintype_prod_eq_pow,Fintype.card_fin]
  have h := Response.SAT.poisson_sum d (arityLayer ν) (counted_prod_integrable ν hg hi h0 hd)
  rw [max_eq_left hd] at h
  have hEq : (fun k => poissonMass d k * ∫ x,armProd g x ∂(arityLayer ν k).toMeasure) =
      fun k => poissonMass d k*t^k := by
    funext k
    rw [hI k]
  rw [hEq] at h
  have hm := (mass_total (d := d*t) (mul_nonneg hd ht)).mul_left (exp (d*t-d))
  have hm' : HasSum (fun k => poissonMass d k*t^k) (exp (d*t-d)) := by
    rw [mul_one] at hm
    apply hm.congr_fun
    intro k
    unfold poissonMass
    rw [← mul_div_assoc,← mul_assoc,← exp_add,show d*t-d+ -(d*t) = -d by ring,mul_pow]
    ring
  exact h.unique (by convert hm' using 2; dsimp [t]; ring)

def positiveField (x : UnitInterval) : ℝ := if 0<x.val then 1 else 0
def noFertile (p : Response.SAT.Input) : ℝ := 1-positiveField p.1*positiveField p.2
def armIdle (a : UnitInterval) : ℝ := if a.val=1 then 1 else 0

theorem positiveField_range (x : UnitInterval) : positiveField x ∈ Set.Icc 0 1 := by
  unfold positiveField; split <;> norm_num

theorem positiveField_measurable : Measurable positiveField :=
  Measurable.ite (measurableSet_lt measurable_const measurable_subtypeVal) measurable_const measurable_const

theorem noFertile_range (p : Response.SAT.Input) : noFertile p ∈ Set.Icc 0 1 := by
  unfold noFertile positiveField
  split <;> split <;> norm_num

theorem noFertile_measurable : Measurable noFertile :=
  measurable_const.sub ((positiveField_measurable.comp measurable_fst).mul
    (positiveField_measurable.comp measurable_snd))

theorem armIdle_measurable : Measurable armIdle :=
  Measurable.ite (measurableSet_eq_fun measurable_subtypeVal measurable_const) measurable_const measurable_const

theorem physical_stay_one (p : Response.SAT.Input) :
    Response.SAT.stay p = 1 ↔ p.1.val = 0 ∨ p.2.val=0 := by
  unfold Response.SAT.stay
  rw [sub_eq_self, mul_eq_zero]

theorem noFertile_exact (p : Response.SAT.Input) :
    noFertile p = if Response.SAT.stay p=1 then 1 else 0 := by
  have hx (h : p.1.val≠0) : 0<p.1.val := lt_of_le_of_ne p.1.property.1 (Ne.symm h)
  have hy (h : p.2.val≠0) : 0<p.2.val := lt_of_le_of_ne p.2.property.1 (Ne.symm h)
  simp only [physical_stay_one,noFertile,positiveField]
  by_cases h : p.1.val=0
  · simp [h]
  · by_cases k : p.2.val=0
    · simp [k]
    · simp [h,k,hx h,hy k]

theorem physical_prod_one {k : ℕ} (a : Fin k → Response.SAT.Input) :
    (∏ j,Response.SAT.stay (a j)) = 1 ↔ ∀ j,Response.SAT.stay (a j)=1 := by
  constructor
  · intro hh j
    have hJ : j ∈ (univ : Finset (Fin k)) := mem_univ _
    have ho : (∏ i ∈ univ.erase j, Response.SAT.stay (a i)) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => (Response.SAT.stay_mem (a i)).1)
        (fun i _ => (Response.SAT.stay_mem (a i)).2)
    have ht := mul_le_of_le_one_left (Response.SAT.stay_mem (a j)).1 ho
    rw [prod_erase_mul _ _ hJ,hh] at ht
    exact le_antisymm (Response.SAT.stay_mem (a j)).2 ht
  · intro h
    simp_rw [h]
    simp

theorem armIdle_prod : armIdle ∘ bareArmValue = armProd noFertile := by
  funext x
  rcases x with ⟨k,a⟩
  change (if (∏ j,Response.SAT.stay (a j))=1 then (1:ℝ) else 0) = ∏ j,noFertile (a j)
  simp only [physical_prod_one]
  by_cases h : ∀ j,Response.SAT.stay (a j)=1
  · rw [ite_eq_left h]
    simp_rw [noFertile_exact,h]
    simp
  · rw [ite_eq_right h]
    obtain ⟨j,hj⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ j) (by simp [noFertile_exact,hj])).symm

theorem true_idle_arm_mean (ρ : Law) {d : ℝ} (hd : 0≤d) :
    (∫ a,armIdle a ∂(Response.SAT.armPrior d ρ).toMeasure) =
      exp (-d*(∫ x,positiveField x ∂ρ.toMeasure)^2) := by
  let ν : ProbabilityMeasure Response.SAT.Input := ⟨Response.SAT.independent ρ ρ,inferInstance⟩
  have he := counted_readArm ρ d
  rw [physicalArm_prior_Poisson] at he
  rw [← he,integral_map bareArmValue_meas.aemeasurable armIdle_measurable.aestronglyMeasurable]
  change (∫ a,(armIdle ∘ bareArmValue) a ∂(countedPoisson d ν).toMeasure) = _
  rw [armIdle_prod]
  have hi : Integrable noFertile ν.toMeasure :=
    (integrable_const 1).mono' noFertile_measurable.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (noFertile_range x).1]
      exact (noFertile_range x).2)
  have hP : Integrable positiveField ρ.toMeasure :=
    (integrable_const 1).mono' positiveField_measurable.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (positiveField_range x).1]
      exact (positiveField_range x).2)
  rw [counted_prod_mean ν noFertile_measurable hi (fun x => (noFertile_range x).1) hd]
  have h₀ : (∫ x,noFertile x ∂ν.toMeasure) = 1-(∫ x,positiveField x ∂ρ.toMeasure)^2 := by
    change (∫ x,1-positiveField x.1*positiveField x.2 ∂ρ.toMeasure.prod ρ.toMeasure) = _
    rw [integral_sub (integrable_const _) (hP.mul_prod hP),integral_prod_mul,pow_two]
    simp
  rw [h₀]
  congr 1
  ring

#print axioms true_idle_arm_mean
end Response.SATModel.ReverseReport
