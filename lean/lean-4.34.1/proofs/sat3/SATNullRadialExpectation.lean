module

public import SATNullRadialMap
public import SATNullInsertIntegral
@[expose] public section

/-! The branchwise lattice bounds survive the true selected two-arm average. -/

noncomputable section
namespace Response.SATSign
open Response.SAT
open Response.Observation (coeff)
open MeasureTheory Finset Set Filter

private theorem norm_integral_sq_le {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {f : A→ℂ} (hf : Integrable f μ)
    (hq : Integrable (fun a => ‖f a‖^2) μ) :
    ‖∫ a, f a ∂μ‖^2≤∫ a, ‖f a‖^2 ∂μ := by
  let m := ‖∫ a, f a ∂μ‖
  let l (a : A) := 2*m*‖f a‖
  have hl : Integrable l μ := hf.norm.const_mul _
  have hc : Integrable (fun _ : A=>m^2) μ := integrable_const _
  have h := integral_mono (hl.sub hc) hq (fun a => by
    change 2*m*‖f a‖-m^2≤‖f a‖^2
    nlinarith only [sq_nonneg (‖f a‖-m)])
  have he := integral_sub hl hc
  simp only [Pi.sub_apply] at h
  rw [he] at h
  unfold l at h
  rw [integral_const_mul,integral_const,probReal_univ,one_smul] at h
  have hN : m≤∫ a, ‖f a‖ ∂μ := norm_integral_le_integral_norm _
  have hm : 0≤m := norm_nonneg _
  nlinarith only [h,mul_le_mul_of_nonneg_left hN hm]

private theorem weighted_average_sq_le {A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] {f : Index→A→ℂ} (hf : ∀ i, Measurable (f i)) (B : ℝ)
    (h : ∀ᵐ a ∂μ, Summable (fun i => coeff i.1*‖f i a‖^2) ∧
      (∑' i, coeff i.1*‖f i a‖^2)≤B) :
    Summable (fun i : Index=>coeff i.1*‖∫ a, f i a ∂μ‖^2) ∧
      (∑' i : Index, coeff i.1*‖∫ a, f i a ∂μ‖^2)≤B := by
  have hc (i : Index) : 0<coeff i.1 := by unfold coeff; positivity
  have hn (i : Index) (a : A) : 0≤coeff i.1*‖f i a‖^2 := mul_nonneg (hc i).le (sq_nonneg _)
  have hb (i : Index) : ∀ᵐ a ∂μ, ‖f i a‖^2≤B/coeff i.1 := h.mono fun a ha => by
    apply (le_div_iff₀ (hc i)).mpr
    rw [mul_comm]
    exact (ha.1.le_tsum i (fun j _ => hn j a)).trans ha.2
  have hI (i : Index) : Integrable (f i) μ := by
    apply (integrable_const (1+B/coeff i.1)).mono' (hf i).aestronglyMeasurable
    filter_upwards [hb i] with a ha
    nlinarith only [ha,sq_nonneg (‖f i a‖-(1/2:ℝ))]
  have hQ (i : Index) : Integrable (fun a => ‖f i a‖^2) μ := by
    apply (integrable_const (B/coeff i.1)).mono' ((hf i).norm.pow_const (2:ℕ)).aestronglyMeasurable
    filter_upwards [hb i] with a ha
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact ha
  have hS (s : Finset Index) : (∑ i∈s, coeff i.1*‖∫ a, f i a ∂μ‖^2)≤B := by
    calc
      _ ≤ ∑ i∈s, ∫ a, coeff i.1*‖f i a‖^2 ∂μ := by
        apply sum_le_sum
        intro i _
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (norm_integral_sq_le (hI i) (hQ i)) (hc i).le
      _ = ∫ a, ∑ i∈s, coeff i.1*‖f i a‖^2 ∂μ :=
        (integral_finsetSum s (fun i _ => (hQ i).const_mul _)).symm
      _ ≤ B := by
        have hAe := h.mono fun a ha => (ha.1.sum_le_tsum s (fun i _ => hn i a)).trans ha.2
        have hi := integrable_finsetSum s (fun i _ => (hQ i).const_mul (coeff i.1))
        have hLe := integral_mono_ae hi (integrable_const B) hAe
        simpa only [integral_const,probReal_univ,one_smul] using hLe
  have hF : 0≤(fun i : Index => coeff i.1*‖∫ a, f i a ∂μ‖^2) :=
    fun i => mul_nonneg (hc i).le (sq_nonneg _)
  exact ⟨summable_of_sum_le hF hS,Real.tsum_le_of_sum_le hF hS⟩

private def priorTransferRead (aligned : Bool) (p x : ℂ) (i : Index) (u : ℝ×ℝ) : ℂ :=
  if aligned then nullRadialTransfer u.1 (1-u.1-u.2) u.2 ((1-u.1)*(1-u.2)) p x i
  else nullRadialTransfer u.2 (-u.2) u.2 (u.2*(1-u.2)) p x i

private theorem priorTransferRead_meas (aligned : Bool) (p x : ℂ) (i : Index) :
    Measurable (priorTransferRead aligned p x i) := by
  cases aligned <;> unfold priorTransferRead nullRadialTransfer nullRadialVector nullRadialMap <;>
    simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

def nullPriorRadialTransfer (aligned : Bool) (p x : ℂ) (i : Index) : ℂ :=
  ∫ a : Input, priorTransferRead aligned p x i (nullPriorValues a) ∂nullPriorArms

private theorem nullPriorValues_ae :
    ∀ᵐ a ∂nullPriorArms, (nullPriorValues a).1∈Ico (0:ℝ) 1 ∧
      (nullPriorValues a).2∈Ico (0:ℝ) 1 := by
  have hu : ∀ᵐ a ∂nullPriorArms, (report a.1 a.2).val<1 := by
    apply (ae_map_iff report_meas.aemeasurable (measurableSet_lt measurable_subtypeVal measurable_const)).mp
    change ∀ᵐ u ∂(scalar SATModel.Boundary.rate SATModel.Boundary.prior).toMeasure, u.val<1
    rw [SATModel.Boundary.stationary]
    exact SATModel.Boundary.regular.1
  have hv : ∀ᵐ a ∂nullPriorArms, (nullOrientation a).val<1 := by
    apply (ae_map_iff nullOrientation_meas.aemeasurable (measurableSet_lt measurable_subtypeVal measurable_const)).mp
    rw [nullOrientation_map]
    exact SATModel.Boundary.regular.1
  filter_upwards [hu,hv] with a hua hva
  exact ⟨⟨(report a.1 a.2).property.1,hua⟩,⟨(nullOrientation a).property.1,hva⟩⟩

/-- The true selected expectation of either inserted-report branch
obeys the same lattice bound as its pointwise transfer. -/
theorem nullPriorRadialTransfer_norm_le (aligned : Bool) {p x : ℂ} (hp : ‖p‖<1) (hx : ‖x‖<1) :
    Summable (fun i : Index=>coeff i.1*‖nullPriorRadialTransfer aligned p x i‖^2) ∧
      (∑' i : Index, coeff i.1*‖nullPriorRadialTransfer aligned p x i‖^2)≤
        2/((1-‖p‖^2)^3*(1-‖x‖^2)) := by
  let _ : IsProbabilityMeasure nullPriorArms := by unfold nullPriorArms independent; infer_instance
  apply weighted_average_sq_le nullPriorArms
    (fun i => (priorTransferRead_meas aligned p x i).comp nullPriorValues_meas)
  filter_upwards [nullPriorValues_ae] with a ha
  cases aligned
  · exact nullRadialTransfer_minus_le ha.2.1 ha.2.2 hp hx
  · exact nullRadialTransfer_plus_le ha.1.1 ha.1.2 ha.2.1 ha.2.2 hp hx

private theorem radialTransfer_ofReal (a b v D p x : ℝ) (j t : ℕ) (hD : D^2=(b+a*v)^2) :
    nullRadialTransfer a b v D p x (j,t) = (nullInsertSecond a b v x j t p:ℂ) := by
  unfold nullRadialTransfer nullRadialMap nullRadialVector nullInsertSecond nullInsertMap nullInsertDen
  push_cast
  have hDc : (D:ℂ)^2=((b:ℂ)+(a:ℂ)*(v:ℂ))^2 := by exact_mod_cast hD
  rw [hDc]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- On real parameters the complex averaged transfer agrees with the two
derivatives of the actual inserted-report moment. -/
theorem nullPriorRadialTransfer_eq_deriv2 (aligned : Bool) {p x : ℝ}
    (hp : p∈Ioo (0:ℝ) 1) (hx : x∈Ico (0:ℝ) 1) (j t : ℕ) :
    nullPriorRadialTransfer aligned p x (j,t) =
      ((deriv (deriv (fun q => ∫ a : Input,
        let U := (nullPriorValues a).1
        let V := (nullPriorValues a).2
        if aligned then nullInsertMoment U (1-U-V) V x (j+2) t q
        else nullInsertMoment V (-V) V x (j+2) t q ∂nullPriorArms)) p:ℝ):ℂ) := by
  rw [nullPriorInsert_deriv2 aligned hx hp j t, ← integral_complex_ofReal]
  unfold nullPriorRadialTransfer
  apply integral_congr_ae
  refine Eventually.of_forall fun a => ?_
  let U := (nullPriorValues a).1
  let V := (nullPriorValues a).2
  cases aligned
  · exact radialTransfer_ofReal V (-V) V (V*(1-V)) p x j t (by ring)
  · exact radialTransfer_ofReal U (1-U-V) V ((1-U)*(1-V)) p x j t (by ring)

end Response.SATSign
