module

public import Response.ER.Compact
public import Response.ER.Kernel
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public section
open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
noncomputable section
namespace Response.ER

variable {k : ℕ} {d : ℝ}

theorem continuous_payoff (j : ℕ) (f : State k → ℝ) :
    Continuous (fun u : Fin j → UnitInterval => eval (inputs u) f) := by
  induction j generalizing f with
  | zero => simp [inputs,eval,continuous_const]
  | succ j ih =>
    let tail := fun (u : Fin (j+1) → UnitInterval) (i : Fin j) => u i.succ
    have ct : Continuous tail := continuous_pi fun i => continuous_apply _
    let g := fun s => ∑ c : Fin k, f (Finset.erase s c)
    have eq (u : Fin (j+1) → UnitInterval) : eval (inputs u) f =
        (u 0).val * eval (inputs (tail u)) f +
        ((1 - (u 0).val) / k) * eval (inputs (tail u)) g := by
      unfold inputs
      rw [List.ofFn_succ,eval]
      exact linear _ _ _ f g
    simp_rw [eq]
    have c : Continuous (fun u : Fin (j+1) → UnitInterval => (u 0).val) :=
      continuous_subtypeVal.comp (continuous_apply _)
    exact (c.mul ((ih f).comp ct)).add
      (((continuous_const.sub c).div_const _).mul ((ih g).comp ct))

def message (hk : 2 ≤ k) {j : ℕ} (u : Fin j → UnitInterval) : UnitInterval :=
  ⟨beta k (inputs u),beta_mem hk _ (inputs_mem u)⟩

theorem continuous_message (hk : 2 ≤ k) (j : ℕ) : Continuous (@message k hk j) :=
  Continuous.subtype_mk ((continuous_payoff j (@many k)).div
    (continuous_Z hk j) (fun u => (z_pos hk u).ne')) _

def outputMeasure (hk : 2 ≤ k) (d : ℝ) (P : Law) : Measure UnitInterval :=
  Measure.sum fun j => ENNReal.ofReal (poissonMass d j) •
    (listLaw P j).map (@message k hk j)

theorem mass_nonneg (hd : 0 ≤ d) (j : ℕ) : 0 ≤ poissonMass d j := by
  unfold poissonMass; positivity

theorem output_prob (hk : 2 ≤ k) (hd : 0 ≤ d) (P : Law) :
    IsProbabilityMeasure (outputMeasure hk d P) := by
  constructor
  unfold outputMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ]
  have h : ∀ j, IsProbabilityMeasure (listLaw P j) := by intro j; unfold listLaw; infer_instance
  have one (j : ℕ) : ((listLaw P j).map (@message k hk j)) Set.univ = 1 := by
    rw [Measure.map_apply (continuous_message hk j).measurable MeasurableSet.univ]
    simp
  simp only [_root_.smul_apply, one, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (mass_nonneg hd) (mass_total hd).summable,
    (mass_total hd).tsum_eq,ENNReal.ofReal_one]

def transform (hk : 2 ≤ k) (hd : 0 ≤ d) (P : Law) : Law :=
  ⟨outputMeasure hk d P,output_prob hk hd P⟩

theorem mean_transform (hk : 2 ≤ k) (hd : 0 ≤ d) (P : Law) {f : UnitInterval → ℝ}
    (hf : Continuous f) :
    HasSum (fun j => poissonMass d j * ∫ u, f (message hk u) ∂(listLaw P j))
      (∫ v, f v ∂(transform hk hd P).toMeasure) := by
  have hint : Integrable f (transform hk hd P).toMeasure :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change Integrable f (Measure.sum _) at hint
  apply (hasSum_integral_measure hint).congr_fun
  intro j
  rw [integral_smul_measure, ENNReal.toReal_ofReal (mass_nonneg hd _),
    integral_map_of_stronglyMeasurable (continuous_message hk j).measurable hf.stronglyMeasurable]
  rfl

theorem continuous_transform (hk : 2 ≤ k) (hd : 0 ≤ d) {f : UnitInterval → ℝ}
    (hf : Continuous f) :
    Continuous (fun P : Law => ∫ v, f v ∂(transform hk hd P).toMeasure) := by
  have ht (P : Law) := (mean_transform hk hd P hf).tsum_eq
  simp_rw [← ht]
  let g := BoundedContinuousFunction.mkOfCompact (ContinuousMap.mk f hf)
  refine continuous_tsum ?_ ((mass_total hd).summable.mul_right ‖g‖) ?_
  · intro j
    have h : Continuous (fun P : Law => ProbabilityMeasure.pi
        (α := fun _ : Fin j => UnitInterval) (fun _ => P)) :=
      ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ => continuous_id)
    exact continuous_const.mul ((ProbabilityMeasure.continuous_integral
      (BoundedContinuousFunction.mkOfCompact (ContinuousMap.mk _
        (hf.comp (continuous_message hk j))))).comp h)
  · intro j P
    rw [norm_mul,Real.norm_eq_abs (poissonMass d j),abs_of_nonneg (mass_nonneg hd j)]
    apply mul_le_mul_of_nonneg_left _ (mass_nonneg hd j)
    have : IsProbabilityMeasure (listLaw P j) := by unfold listLaw; infer_instance
    simpa using norm_integral_le_of_norm_le_const (μ := listLaw P j)
      (f := fun u => f (message hk u))
      (Filter.Eventually.of_forall (fun u => g.norm_coe_le_norm (message hk u)))

theorem add_letter (hk : 2 ≤ k) (hd : 0 ≤ d) (P : Law) (v : UnitInterval) :
    HasSum (fun j => poissonMass d j *
      ∫ u, log (Z k (v.val :: inputs u)) - log (Z k (inputs u)) ∂(listLaw P j))
    (∫ w, log (q k w v) ∂(transform hk hd P).toMeasure) := by
  have h : Continuous (fun w : UnitInterval => log (q k w v)) := by
    apply Continuous.log _ (fun w => (q_pos hk w v).ne')
    unfold q
    fun_prop
  apply (mean_transform hk hd P h).congr_fun
  intro j
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro u
  have he : 0 < q k (beta k (inputs u)) v := q_pos hk (message hk u) v
  dsimp only
  rw [factor hk _ (inputs_mem u),Real.log_mul (z_pos hk u).ne' he.ne',add_sub_cancel_left]
  rfl
end Response.ER
