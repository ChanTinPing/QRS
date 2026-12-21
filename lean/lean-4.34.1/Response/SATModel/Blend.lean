module

public import Response.SATModel.Readout
@[expose] public section

/-!
# Survival interpolation

Warnings are represented by their survival probability, not by their hit
probability. Interpolating the law of a single warning interpolates the
exponent of *every* monomial of the product arm, including its inverse.
-/

noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real
open ER (Law UnitInterval)
open SAT (Input independent)
open SATSign (invValue invValue_meas invValue_nonneg)
open scoped ENNReal

def Alive (P : Law) : Prop :=
  (∀ᵐ z ∂P.toMeasure, 0 < z.val) ∧ Integrable invValue P.toMeasure

def reciprocal (P : Law) := ∫ z, invValue z ∂P.toMeasure

theorem reciprocal_nonneg (P : Law) : 0 ≤ reciprocal P :=
  integral_nonneg invValue_nonneg

theorem alive_warning {P : Law} (hp : SAT.Regular P) : Alive (warning P) :=
  ⟨SATSign.positive_avoid hp,(SATSign.pairInv_push hp).1⟩

variable {P Q : Law} {t d : ℝ}

def blend (P Q : Law) (t : ℝ) : Law :=
  if ht : t ∈ Set.Icc (0:ℝ) 1 then
    (⟨ENNReal.ofReal (1-t) • P.toMeasure + ENNReal.ofReal t • Q.toMeasure, by
      constructor
      rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, measure_univ, measure_univ,
        smul_eq_mul,smul_eq_mul,mul_one,mul_one,
        ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel]
      exact ENNReal.ofReal_one⟩ : Law)
  else P

theorem blend_apply (ht : t ∈ Set.Icc (0:ℝ) 1) (P Q : Law) :
    (blend P Q t).toMeasure =
    ENNReal.ofReal (1-t) • P.toMeasure + ENNReal.ofReal t • Q.toMeasure := by
  unfold blend
  exact congrArg ProbabilityMeasure.toMeasure (dite_eq_left ht)

@[simp] theorem blend_zero (P Q : Law) : blend P Q 0 = P := by
  apply ProbabilityMeasure.toMeasure_injective
  simp [blend_apply (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp)]

@[simp] theorem blend_one (P Q : Law) : blend P Q 1 = Q := by
  apply ProbabilityMeasure.toMeasure_injective
  simp [blend_apply (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp)]

theorem integral_blend (ht : t ∈ Set.Icc (0:ℝ) 1) {f : UnitInterval → ℝ}
    (hp : Integrable f P.toMeasure) (hq : Integrable f Q.toMeasure) :
    (∫ z,f z ∂(blend P Q t).toMeasure) =
      (1-t)*(∫ z,f z ∂P.toMeasure) + t*(∫ z,f z ∂Q.toMeasure) := by
  rw [blend_apply ht,integral_add_measure (hp.smul_measure ENNReal.ofReal_ne_top)
    (hq.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ht.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2),smul_eq_mul,smul_eq_mul]

theorem moment_blend (ht : t ∈ Set.Icc (0:ℝ) 1) (P Q : Law) (j : ℕ) :
    moment (blend P Q t) j = (1-t)*moment P j + t*moment Q j :=
  integral_blend ht (SAT.compact_int (continuous_subtypeVal.pow _))
    (SAT.compact_int (continuous_subtypeVal.pow _))

theorem Alive.blend_on (hp : Alive P) (hq : Alive Q) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Alive (blend P Q t) := by
  rw [Alive,blend_apply ht]
  refine ⟨?_,(hp.2.smul_measure ENNReal.ofReal_ne_top).add_measure
    (hq.2.smul_measure ENNReal.ofReal_ne_top)⟩
  rw [ae_add_measure_iff,ae_iff,ae_iff,_root_.smul_apply,_root_.smul_apply,
    ae_iff.mp hp.1,ae_iff.mp hq.1,smul_zero,smul_zero]
  exact ⟨rfl,rfl⟩

theorem word_inverse (hp : Alive P) (n : ℕ) :
    Integrable invValue (word P n).toMeasure ∧
      (∫ x, invValue x ∂(word P n).toMeasure) = (reciprocal P)^n := by
  induction n with
  | zero =>
    change Integrable invValue (Measure.dirac Response.SAT.fullValue) ∧
      (∫ x, invValue x ∂Measure.dirac Response.SAT.fullValue) = _
    constructor
    · exact integrable_dirac (by simp)
    · simp [invValue,Response.SAT.fullValue]
  | succ n ih =>
    let R := word P n
    have hm : (word P (n+1)).toMeasure =
        (independent R P).map (Function.uncurry Response.SAT.mult) := rfl
    rw [hm]
    constructor
    · apply (integrable_map_measure invValue_meas.aestronglyMeasurable
        Response.SAT.mult_cont.measurable.aemeasurable).2
      have hI := ih.1.mul_prod hp.2
      convert hI using 1
      · funext p
        change (p.1.val*p.2.val)⁻¹ = p.1.val⁻¹*p.2.val⁻¹
        exact mul_inv _ _
      · rfl
    · rw [integral_map Response.SAT.mult_cont.measurable.aemeasurable
        invValue_meas.aestronglyMeasurable]
      have hf : (fun p : UnitInterval × UnitInterval => invValue ((Function.uncurry Response.SAT.mult) p))
          = (fun p => invValue p.1*invValue p.2) := by
        funext p
        exact mul_inv _ _
      rw [hf]
      unfold independent
      rw [integral_prod_mul invValue invValue]
      exact congrArg₂ (·*·) ih.2 rfl

theorem arm_inverse {rate : ℝ} (hp : Alive P) (hd : 0 ≤ rate) :
    Integrable invValue (arm rate P).toMeasure ∧
      (∫ x, invValue x ∂(arm rate P).toMeasure) = Real.exp (rate*(reciprocal P-1)) := by
  let A := reciprocal P
  have hh (n : ℕ) := word_inverse hp n
  have hs := (NormedSpace.expSeries_div_hasSum_exp (rate*A)).mul_left (Real.exp (-rate))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, show -rate+rate*A=rate*(A-1) by ring] at hs
  have he (n : ℕ) :
      Response.ER.poissonMass rate n * ∫ x, invValue x ∂(word P n).toMeasure =
      Real.exp (-rate)*((rate*A)^n / (n.factorial:ℝ)) := by
    rw [(hh n).2, Response.ER.poissonMass,mul_pow]
    dsimp [A]
    ring
  have hInt : Integrable invValue (arm rate P).toMeasure := by
    change Integrable invValue (Measure.sum (fun n =>
      ENNReal.ofReal (Response.ER.poissonMass (max rate 0) n) • (word P n).toMeasure))
    rw [max_eq_left hd]
    apply integrable_sum_measure
    · intro n
      exact (hh n).1.smul_measure ENNReal.ofReal_ne_top
    · simp_rw [Real.norm_eq_abs, abs_of_nonneg (invValue_nonneg _)]
      simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (Response.ER.mass_nonneg hd _),
        smul_eq_mul, he]
      exact hs.summable
  refine ⟨hInt,?_⟩
  have ht := Response.SAT.poisson_sum rate (word P) hInt
  rw [max_eq_left hd] at ht
  exact ht.unique (hs.congr_fun fun n => he n)


theorem Alive.compound (hp : Alive P) (hd : 0 ≤ d) : Alive (arm d P) :=
  ⟨arm_pos hp.1 d,(arm_inverse hp hd).1⟩

def reserve (d : ℝ) (P Q : Law) := exp (d*(reciprocal P + reciprocal Q))

theorem reserve_bound (hp : Alive P) (hq : Alive Q) (hd : 0 ≤ d)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    reciprocal (arm d (blend P Q t)) ≤ reserve d P Q := by
  unfold reciprocal reserve
  rw [(arm_inverse (hp.blend_on hq ht) hd).2]
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hd
  have h : reciprocal (blend P Q t) = (1-t)*reciprocal P+t*reciprocal Q :=
    integral_blend ht hp.2 hq.2
  rw [h]
  nlinarith [reciprocal_nonneg P, reciprocal_nonneg Q,ht.1,ht.2]

#print axioms reserve_bound
end Response.SATModel.Field
