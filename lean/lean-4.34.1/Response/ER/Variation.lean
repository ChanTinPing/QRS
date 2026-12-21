module

public import Response.ER.Transform
public import Mathlib.MeasureTheory.Integral.Pi
@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped NNReal ENNReal Topology
noncomputable section
namespace Response.ER

variable {k : ℕ}
def mix (P Q : Law) (t : UnitInterval) : Law :=
  ⟨ENNReal.ofReal (1-t.val) • P.toMeasure + ENNReal.ofReal t.val • Q.toMeasure, by
    constructor
    simp only [Measure.add_apply, _root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr t.property.2) t.property.1,sub_add_cancel,
        ENNReal.ofReal_one]⟩

theorem mix_integral (P Q : Law) (t : UnitInterval) {f : UnitInterval → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂(mix P Q t).toMeasure) =
    (1-t.val) * (∫ x, f x ∂P.toMeasure) + t.val * ∫ x, f x ∂Q.toMeasure := by
  have hi (R : Law) : Integrable f R.toMeasure :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold mix
  simp only [ProbabilityMeasure.coe_mk]
  rw [integral_add_measure ((hi P).smul_measure ENNReal.ofReal_ne_top)
    ((hi Q).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr t.property.2),ENNReal.toReal_ofReal t.property.1]
  rfl

theorem mix_continuous (P Q : Law) : Continuous (mix P Q) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  simp_rw [mix_integral P Q _ f.continuous]
  fun_prop

def origin : UnitInterval := ⟨0,le_rfl,zero_le_one⟩
@[simp] theorem mix_origin (P Q : Law) : mix P Q origin = P := by
  apply ProbabilityMeasure.toMeasure_injective
  simp [mix,origin]

def loss (k : ℕ) (Q : Law) (u : UnitInterval) : ℝ :=
  ∫ v, -log (q k u v) ∂Q.toMeasure

theorem logq_cont (hk : 2 ≤ k) :
    Continuous (fun z : UnitInterval × UnitInterval => -log (q k z.1 z.2)) := by
  apply Continuous.neg
  refine Continuous.log ?_ (fun z => (q_pos hk z.1 z.2).ne')
  unfold q
  fun_prop

theorem loss_cont (hk : 2 ≤ k) (Q : Law) : Continuous (loss k Q) := by
  unfold loss
  simpa using continuous_parametric_integral_of_continuous
    (μ := Q.toMeasure) (f := fun u v : UnitInterval => -log (q k u v))
    (logq_cont hk) isCompact_univ

theorem loss_bound (hk : 2 ≤ k) (Q : Law) (u : UnitInterval) :
    ‖loss k Q u‖ ≤ -log (1-1/(k:ℝ)) := by
  unfold loss
  have h (v : UnitInterval) : ‖-log (q k u v)‖ ≤ -log (1-1/(k:ℝ)) := by
    have h₁ : 1-1/(k:ℝ) ≤ q k u v := by
      apply sub_le_sub_left
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (mul_le_of_le_one_left (sub_nonneg.mpr v.property.2)
        (sub_le_self _ u.property.1)).trans (sub_le_self _ v.property.1)
    have h₂ : q k u v ≤ 1 :=
      sub_le_self _ (div_nonneg (mul_nonneg (sub_nonneg.mpr u.property.2)
        (sub_nonneg.mpr v.property.2)) (by positivity))
    rw [norm_neg,Real.norm_eq_abs,abs_of_nonpos (log_nonpos (q_pos hk u v).le h₂)]
    exact neg_le_neg (log_le_log (base_pos hk) h₁)
  simpa using norm_integral_le_of_norm_le_const (μ := Q.toMeasure)
    (Filter.Eventually.of_forall h)

theorem energy_loss (hk : 2 ≤ k) (P Q : Law) :
    energy k P Q = ∫ u, loss k Q u ∂P.toMeasure :=
  integral_prod _ ((logq_cont hk).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem energy_symm (hk : 2 ≤ k) (P Q : Law) : energy k P Q = energy k Q P := by
  apply (energy_series hk P Q).unique
  apply (energy_series hk Q P).congr_fun
  intro n; ring

theorem energy_mix (hk : 2 ≤ k) (P Q R : Law) (t : UnitInterval) :
    energy k (mix P Q t) R = (1-t.val) * energy k P R + t.val * energy k Q R := by
  simp only [energy_loss hk]
  exact mix_integral _ _ _ (loss_cont hk R)

abbrev ArrayLaw (j : ℕ) := Fin j → Law
def joint {j : ℕ} (R : ArrayLaw j) : Measure (Fin j → UnitInterval) :=
  (ProbabilityMeasure.pi (α := fun _ => UnitInterval) R).toMeasure
instance {j : ℕ} (R : ArrayLaw j) : IsProbabilityMeasure (joint R) := by
  unfold joint; infer_instance

def logVertex (k : ℕ) {j : ℕ} (R : ArrayLaw j) :=
  ∫ u, log (Z k (inputs u)) ∂joint R

def dropInput {j : ℕ} (R : ArrayLaw (j+1)) (i : Fin (j+1)) : ArrayLaw j :=
  fun l => R (i.succAbove l)

def impact (hk : 2 ≤ k) {j : ℕ} (R : ArrayLaw j) (P : Law) :=
  ∫ u, loss k P (message hk u) ∂joint R

theorem impact_cont (hk : 2 ≤ k) (j : ℕ) (P : Law) :
    Continuous (fun R : ArrayLaw j => impact hk R P) :=
  (ProbabilityMeasure.continuous_integral
    (BoundedContinuousFunction.mkOfCompact (ContinuousMap.mk _
      ((loss_cont hk P).comp (continuous_message hk j))))).comp ProbabilityMeasure.continuous_pi

theorem z_insert (hk : 2 ≤ k) {j : ℕ} (i : Fin (j+1)) (v : UnitInterval)
    (u : Fin j → UnitInterval) :
    Z k (inputs (i.insertNth (α := fun _ => UnitInterval) v u)) =
      Z k (v.val :: inputs u) := by
  rw [inclusion_exclusion hk,inclusion_exclusion hk]
  apply sum_congr rfl
  intro r _
  simp only [avoiding,inputs,List.map_cons,List.prod_cons,List.map_ofFn,List.prod_ofFn,
    Function.comp_apply]
  rw [Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem split_vertex (hk : 2 ≤ k) {j : ℕ} (R : ArrayLaw (j+1)) (i : Fin (j+1)) :
    logVertex k R = logVertex k (dropInput R i) - impact hk (dropInput R i) (R i) := by
  let F := fun z : UnitInterval × (Fin j → UnitInterval) =>
    log (Z k (inputs z.2)) + log (q k (message hk z.2) z.1)
  have hF : Continuous F :=
    (((continuous_Z hk j).log fun u => (z_pos hk u).ne').comp continuous_snd).add
      (((logq_cont hk).neg.comp (((continuous_message hk j).comp continuous_snd).prodMk
        continuous_fst)) |>.congr (by intro z; simp))
  have eq : logVertex k R = ∫ z, F z ∂((R i).toMeasure.prod (joint (dropInput R i))) := by
    unfold logVertex joint
    rw [ProbabilityMeasure.toMeasure_pi, ← ((measurePreserving_piFinSuccAbove
      (α := fun _ => UnitInterval) (fun l => (R l).toMeasure) i).symm).integral_comp']
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk,z_insert hk, factor hk _ (inputs_mem _)]
    exact Real.log_mul (z_pos hk z.2).ne' (q_pos hk (message hk z.2) z.1).ne'
  rw [eq,integral_prod_symm _ (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hi (u : Fin j → UnitInterval) : (∫ v, F (v,u) ∂(R i).toMeasure) =
      log (Z k (inputs u)) - loss k (R i) (message hk u) := by
    have hc : Continuous (fun v : UnitInterval => log (q k (message hk u) v)) := by
      refine Continuous.log ?_ (fun v => (q_pos hk _ _).ne')
      unfold q; fun_prop
    dsimp only [F,loss]
    rw [integral_add (integrable_const (log (Z k (inputs u))))
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),integral_neg]
    simp
  simp_rw [hi]
  exact integral_sub (((continuous_Z hk j).log fun u => (z_pos hk u).ne').integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (((loss_cont hk (R i)).comp
      (continuous_message hk j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
end Response.ER
