module

public import SATEnergyMeasuredRelayState
public import SATEnergyRelayMean
@[expose] public section

/-!
# The measured physical North relay contracts at 0.97

The only law-level calibrations are the actual full bare-arm coefficient,
the actual outgoing field moment, and the same-cavity parent-sign flip
preserving soft mass. The new sibling eligibility is paid by the real
off-path loss. This theorem is about North's measured operator, not a
construction of the time-dependent hidden trajectory.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Filter MeasureTheory Response.ER Response.SATModel

namespace NorthRoundState
variable {Ω : Type*} [MeasurableSpace Ω] (T : NorthRoundState Ω)
  (μ : Measure Ω) [IsProbabilityMeasure μ]

def loss (n : ℕ) := ∫ s, T.lossCoeff n s ∂μ
def increase (n : ℕ) := ∫ s, T.oldFalse s*(T.U s)^n ∂μ

structure Calibrated : Prop where
  bareRow : ∀ n, (∫ s,T.row n s ∂μ) = northCavityRow n
  trueMoment : ∀ n, (∫ s,(T.U s)^n ∂μ) = moment avPrior n
  sameSoftFlip : ∀ n,
    (∫ s,(T.C s-T.soft s)*(T.V s)^n ∂μ) = ∫ s,(T.C s-T.soft s)*(T.U s)^n ∂μ

theorem integrable_unit_variable {f : Ω → ℝ} (hm : Measurable f)
    (hf : ∀ s, f s ∈ Set.Icc 0 1) : Integrable f μ :=
  (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (Eventually.of_forall (fun s => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hf s).1]
    exact (hf s).2))

theorem UplusC (s : Ω) : T.U s+T.C s ≤ 1 := physical_fieldU_plus_C (T.armA s) (T.armD s)
theorem C_range (s : Ω) : T.C s ∈ Set.Icc 0 1 :=
  ⟨(T.C_pos s).le,(le_add_of_nonneg_left (T.U_range s).1).trans (T.UplusC s)⟩

theorem integrable_softCoeff (n : ℕ) : Integrable (T.softCoeff n) μ :=
  integrable_unit_variable μ (T.measSoftCoeff n) (T.softCoeff_range n)
theorem integrable_lossCoeff (n : ℕ) : Integrable (T.lossCoeff n) μ :=
  integrable_unit_variable μ (T.measLossCoeff n) (T.lossCoeff_range n)

theorem integrable_U_power (n : ℕ) : Integrable (fun s => (T.U s)^n) μ :=
  integrable_unit_variable μ (T.measU.pow_const _) (fun s =>
    ⟨pow_nonneg (T.U_range s).1 _,pow_le_one₀ (T.U_range s).1 (T.U_range s).2.le⟩)

theorem integrable_false_power (n : ℕ) : Integrable (fun s => T.oldFalse s*(T.U s)^n) μ := by
  refine integrable_unit_variable μ (T.measOldFalse.mul (T.measU.pow_const _)) (fun s => ?_)
  have hn := pow_nonneg (T.U_range s).1 n
  have hv := pow_le_one₀ (T.U_range s).1 (T.U_range s).2.le (n := n)
  exact ⟨mul_nonneg (T.falseRange s).1 hn,
    (mul_le_of_le_one_right (T.falseRange s).1 hv).trans
      ((T.falseRange s).2.trans ((sub_le_self _ (T.softRange s).1).trans (T.C_range s).2))⟩

theorem integrable_missing_soft_power (n : ℕ) (r : Ω → ℝ)
    (hm : Measurable r) (hr : ∀ s, r s ∈ Set.Icc 0 1) :
    Integrable (fun s => (T.C s-T.soft s)*(r s)^n) μ := by
  refine integrable_unit_variable μ ((T.measC.sub T.measSoft).mul (hm.pow_const _)) (fun s => ?_)
  have hC := sub_nonneg.mpr (T.softRange s).2
  exact ⟨mul_nonneg hC (pow_nonneg (hr s).1 _),
    (mul_le_of_le_one_right hC (pow_le_one₀ (hr s).1 (hr s).2)).trans
      ((sub_le_self _ (T.softRange s).1).trans (T.C_range s).2)⟩

theorem mean_softCoeff (cal : T.Calibrated μ) (n : ℕ) :
    (∫ s,T.softCoeff n s ∂μ) = northCavityRow n - T.loss μ n := by
  apply eq_sub_of_add_eq
  unfold loss
  rw [← integral_add (T.integrable_softCoeff μ n) (T.integrable_lossCoeff μ n)]
  have h (s : Ω) : T.softCoeff n s + T.lossCoeff n s = T.row n s := by unfold softCoeff lossCoeff; ring
  simp_rw [h]
  exact cal.bareRow n

theorem mean_siblingCoeff (cal : T.Calibrated μ) (n : ℕ) :
    (∫ s,T.siblingCoeff n s ∂μ) = moment avPrior (n+1) + T.increase μ n := by
  have he (s : Ω) : T.siblingCoeff n s = (T.U s)^(n+1)+T.oldFalse s*(T.U s)^n := by
    unfold siblingCoeff
    rw [pow_succ]
    ring
  simp_rw [he]
  rw [integral_add (T.integrable_U_power μ _) (T.integrable_false_power μ _),cal.trueMoment]
  rfl

omit [IsProbabilityMeasure μ] in
theorem increase_nonneg (n : ℕ) : 0 ≤ T.increase μ n :=
  integral_nonneg (fun s => mul_nonneg (T.falseRange s).1 (pow_nonneg (T.U_range s).1 _))

theorem increase_le_loss (cal : T.Calibrated μ) (n : ℕ) : T.increase μ n ≤ T.loss μ n := by
  have hU : ∀ s, T.U s ∈ Set.Icc 0 1 := fun s => ⟨(T.U_range s).1,(T.U_range s).2.le⟩
  have hV : ∀ s, T.V s ∈ Set.Icc 0 1 := fun s => by
    have h := physical_fieldU_range (T.armD s) (T.armA s)
    have he : fieldU (T.D s) (T.A s) = T.V s := by unfold V fieldU fieldV fieldW; congr 1; ring
    exact he ▸ ⟨h.1,h.2.le⟩
  have hmV : Measurable T.V := by
    unfold V fieldV fieldW
    have hA := T.measA
    have hD := T.measD
    fun_prop
  calc
    _ ≤ ∫ s,(T.C s-T.soft s)*(T.U s)^n ∂μ :=
      integral_mono (T.integrable_false_power μ n)
        (T.integrable_missing_soft_power μ n T.U T.measU hU)
        (fun s => mul_le_mul_of_nonneg_right (T.falseRange s).2 (pow_nonneg (T.U_range s).1 _))
    _ = ∫ s,(T.C s-T.soft s)*(T.V s)^n ∂μ := (cal.sameSoftFlip n).symm
    _ ≤ _ := integral_mono (T.integrable_missing_soft_power μ n T.V hmV hV)
      (T.integrable_lossCoeff μ n) (fun s =>
        localRelayRow_real_offpath_loss (T.armA s) (T.armD s) schurWitness schurWitness_unit
          (by norm_num [schurWitness,schurHead]) (T.softRange s).2 n)

theorem mean_sibling_tail (cal : T.Calibrated μ) {n : ℕ} (hn : 10 ≤ n) :
    moment avPrior (n+1) + T.increase μ n ≤ moment avPrior 10 := by
  rw [← T.mean_siblingCoeff μ cal n,← cal.trueMoment 10]
  refine (integral_mono (integrable_unit_variable μ (T.measSiblingCoeff n) (T.siblingCoeff_range n))
    (T.integrable_U_power μ n) (fun s => ?_)).trans ?_
  · apply mul_le_of_le_one_left (pow_nonneg (T.U_range s).1 _)
    exact (add_le_add le_rfl ((T.falseRange s).2.trans (sub_le_self _ (T.softRange s).1))).trans (T.UplusC s)
  exact integral_mono (T.integrable_U_power μ n) (T.integrable_U_power μ 10)
    (fun s => pow_le_pow_of_le_one (T.U_range s).1 (T.U_range s).2.le hn)

theorem response_nonneg (d x : ℝ) (hd : 0 ≤ d) (hx : x ∈ Set.Ico 0 1) :
    0 ≤ T.response μ d x := by
  rw [T.response_coefficients μ d x hx]
  exact tsum_nonneg (fun n => mul_nonneg (mul_nonneg (mul_nonneg hd
    (integral_nonneg (fun s => (T.softCoeff_range n s).1)))
    (integral_nonneg (fun z => (T.siblingCoeff_range n z).1))) (pow_nonneg hx.1 _))

theorem actual_AV_response_le (cal : T.Calibrated μ) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    T.response μ (3*avDensity) x ≤ (97/100:ℝ)*northWitnessEval x := by
  let f := fun n => ((3*avDensity)*(∫ s,T.softCoeff n s ∂μ)*(∫ z,T.siblingCoeff n z ∂μ))*x^n
  let g := fun n => (97/100:ℝ)*(schurWitness n*x^n)
  have hcoeff (n : ℕ) : f n ≤ g n := by
    calc
      f n = (3*avDensity)*(moment avPrior (n+1)+T.increase μ n)*(northCavityRow n-T.loss μ n)*x^n := by
        unfold f
        rw [T.mean_softCoeff μ cal n,T.mean_siblingCoeff μ cal n]
        ring
      _ ≤ ((97/100:ℝ)*schurWitness n)*x^n :=
        mul_le_mul_of_nonneg_right
          (actual_AV_north_compensated (T.increase μ) (T.loss μ) n
            (T.increase_nonneg μ n) (T.increase_le_loss μ cal n) (fun hn => T.mean_sibling_tail μ cal hn))
          (pow_nonneg hx.1 _)
      _ = g n := by unfold g; ring
  have hnon (n : ℕ) : 0 ≤ f n :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Boundary.density_pos.le)
      (integral_nonneg (fun s => (T.softCoeff_range n s).1)))
      (integral_nonneg (fun z => (T.siblingCoeff_range n z).1))) (pow_nonneg hx.1 _)
  have hg : Summable g :=
    (Summable.of_nonneg_of_le (fun n => mul_nonneg (schurWitness_unit n).1 (pow_nonneg hx.1 _))
      (fun n => mul_le_of_le_one_left (pow_nonneg hx.1 _) (schurWitness_unit n).2)
      (hasSum_geometric_of_lt_one hx.1 hx.2).summable).mul_left _
  rw [T.response_coefficients μ _ x hx,northWitnessEval,← tsum_mul_left]
  exact (Summable.of_nonneg_of_le hnon hcoeff hg).tsum_le_tsum hcoeff hg

end NorthRoundState

#print axioms NorthRoundState.mean_sibling_tail
#print axioms NorthRoundState.increase_le_loss
#print axioms NorthRoundState.actual_AV_response_le
end Response.SATModel.EnergyBridge
