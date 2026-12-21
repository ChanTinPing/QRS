module

public import Response.SATModel.Certified
@[expose] public section
noncomputable section
namespace Response.SATModel.Field.Mesh.Ray
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology ENNReal
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

def invSq (z : UnitInterval) := z.val⁻¹^2
theorem invSq_meas : Measurable invSq := by unfold invSq;fun_prop
theorem invSq_nonneg (z : UnitInterval) : 0 ≤ invSq z := sq_nonneg _
def invPrice (P : Law) := ∫ z, invSq z ∂P.toMeasure

variable {P : Law}
theorem word_price (hp : Integrable invSq P.toMeasure) (n : ℕ) :
    Integrable invSq (word P n).toMeasure ∧
      (∫ x, invSq x ∂(word P n).toMeasure) = (invPrice P)^n := by
  induction n with
  | zero =>
    change Integrable invSq (Measure.dirac Response.SAT.fullValue) ∧
      (∫ x, invSq x ∂Measure.dirac Response.SAT.fullValue) = _
    constructor
    · exact integrable_dirac (by simp)
    · simp [invSq,Response.SAT.fullValue]
  | succ n ih =>
    let R := word P n
    have hm : (word P (n+1)).toMeasure =
        (independent R P).map (Function.uncurry Response.SAT.mult) := rfl
    rw [hm]
    constructor
    · apply (integrable_map_measure invSq_meas.aestronglyMeasurable
        Response.SAT.mult_cont.measurable.aemeasurable).2
      have hI := ih.1.mul_prod hp
      convert hI using 1
      · funext p
        simp only [Function.comp_apply,Function.uncurry,invSq,SAT.mult,mul_inv,mul_pow]
      · rfl
    · rw [integral_map Response.SAT.mult_cont.measurable.aemeasurable
        invSq_meas.aestronglyMeasurable]
      have hf : (fun p : UnitInterval × UnitInterval => invSq ((Function.uncurry Response.SAT.mult) p))
          = (fun p => invSq p.1*invSq p.2) := by
        funext p
        simp only [Function.uncurry,invSq,SAT.mult,mul_inv,mul_pow]
      rw [hf]
      unfold independent
      rw [integral_prod_mul invSq invSq]
      exact congrArg₂ (·*·) ih.2 rfl

theorem arm_price {rate : ℝ} (hp : Integrable invSq P.toMeasure) (hd : 0 ≤ rate) :
    Integrable invSq (arm rate P).toMeasure ∧
      (∫ x, invSq x ∂(arm rate P).toMeasure) = Real.exp (rate*(invPrice P-1)) := by
  let A := invPrice P
  have hh (n : ℕ) := word_price hp n
  have hs := (NormedSpace.expSeries_div_hasSum_exp (rate*A)).mul_left (Real.exp (-rate))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, show -rate+rate*A=rate*(A-1) by ring] at hs
  have he (n : ℕ) :
      Response.ER.poissonMass rate n * ∫ x, invSq x ∂(word P n).toMeasure =
      Real.exp (-rate)*((rate*A)^n / (n.factorial:ℝ)) := by
    rw [(hh n).2, Response.ER.poissonMass,mul_pow]
    dsimp [A]
    ring
  have hInt : Integrable invSq (arm rate P).toMeasure := by
    change Integrable invSq (Measure.sum (fun n =>
      ENNReal.ofReal (Response.ER.poissonMass (max rate 0) n) • (word P n).toMeasure))
    rw [max_eq_left hd]
    apply integrable_sum_measure
    · intro n
      exact (hh n).1.smul_measure ENNReal.ofReal_ne_top
    · simp_rw [Real.norm_eq_abs, abs_of_nonneg (invSq_nonneg _)]
      simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (Response.ER.mass_nonneg hd _),
        smul_eq_mul, he]
      exact hs.summable
  refine ⟨hInt,?_⟩
  have ht := Response.SAT.poisson_sum rate (word P) hInt
  rw [max_eq_left hd] at ht
  exact ht.unique (hs.congr_fun fun n => he n)

theorem table_price (l : Table) (h : purse l = 10^18) {hl : 0 < purse l} :
    invPrice (law l hl) ≤ (quote l 1024 961:ℝ)/10^24 + 0.000001 := by
  refine (quote_bound l h 1024 961 (by decide) invSq ?_).2
  intro i
  simp only [position,invSq,←inv_pow,inv_div,←pow_mul,mul_comm i 2]
  rw [pow_mul]
  norm_num

theorem trial_price : invPrice trial ≤ 2.92 := by
  have h := table_price pilot pilot_mass (hl:=pilot_pos)
  have hu : (quote pilot 1024 961:ℝ) ≤ 2919*10^21 := by
    exact_mod_cast (show quote pilot 1024 961 ≤ 2919*10^21 by decide +kernel)
  unfold trial
  linarith only [h,hu]

theorem small_price : invPrice surrogate ≤ 63000 := by
  have h := table_price small small_mass (hl:=small_pos)
  have hu : (quote small 1024 961:ℝ) ≤ 62999*10^24 := by
    exact_mod_cast (show quote small 1024 961 ≤ 62999*10^24 by decide +kernel)
  unfold surrogate
  linarith only [h,hu]

theorem compound_price : invPrice (arm central trial) ≤ 300000 := by
  have hr := rates_band central_rates
  have hd := (pad_pos hr).le
  have hi : Integrable invSq trial.toMeasure :=
    (deposit_int _ _).smul_measure ENNReal.ofReal_ne_top
  have he : central*(invPrice trial-1) ≤ (18:ℕ)*log 2 := by
    have hx : central ≤ 6.401 := by norm_num [central,lo,Field.hi,lower,upper]
    norm_num
    linarith only [mul_le_mul_of_nonneg_left trial_price hd,hx,log_two_gt_d9]
  rw [invPrice,(arm_price hi hd).2]
  apply (Real.exp_le_exp.mpr he).trans
  rw [exp_natCast_mul,Real.exp_log (by norm_num)]
  norm_num

#print axioms compound_price
#print axioms small_price
end Response.SATModel.Field.Mesh.Ray
