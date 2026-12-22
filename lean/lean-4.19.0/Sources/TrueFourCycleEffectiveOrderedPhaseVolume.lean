module

public import TrueFourCycleEffectiveDuplicatePathProduct
public import TrueFourCycleEffectiveOrderedArmIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset intervalIntegral
open scoped BigOperators Interval
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem effective_finite_ordered_arm_mass_succ {k : ℕ}
    (μ : Fin (k+1)→Measure ℝ) [∀ i,IsFiniteMeasure (μ i)]
    (w : Fin (k+1)→ℝ→ℝ)
    (hMeas : ∀ i,Measurable (w i)) (hB : ∀ i u,|w i u|≤1) (a b : ℝ) :
    effectiveOrderedArmMass μ w a b =
      ∫ z,if a<z ∧ z<b then w 0 z *
        effectiveOrderedArmMass (fun i=>μ i.succ) (fun i=>w i.succ) a z else 0 ∂μ 0 := by
  let M := fun x : Fin (k+1)→ℝ=> if EffectiveOrderedMarkWindow x (k+1) a b
    then ∏ i,w i (x i) else 0
  have hM : Measurable M :=
    Measurable.ite (effective_ordered_arm_window_measurable a b)
      (Finset.measurable_prod _ (fun i _=>(hMeas i).comp (measurable_pi_apply i))) measurable_const
  have hI : Integrable M (Measure.pi μ) := by
    apply Integrable.mono' (integrable_const (1:ℝ)) hM.aestronglyMeasurable
    filter_upwards [] with x
    change ‖if EffectiveOrderedMarkWindow x (k+1) a b then ∏ i,w i (x i) else 0‖≤1
    split
    · rw [Real.norm_eq_abs,Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _=>abs_nonneg _) (fun i _=>hB i (x i))
    · simp
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1)=>ℝ) 0
  have hPres := measurePreserving_piFinSuccAbove μ (0 : Fin (k+1))
  rw [Fin.succAbove_zero] at hPres
  let μ' := (Measure.pi (fun i : Fin k=>μ i.succ))
  have hI' : Integrable (M ∘ e.symm) ((μ 0).prod μ') :=
    (hPres.symm e).integrable_comp_emb e.symm.measurableEmbedding |>.mpr hI
  change (∫ x,M x ∂Measure.pi μ)=_
  rw [←(hPres.symm e).integral_comp' M]
  change (∫ x,(M ∘ e.symm) x ∂(μ 0).prod μ')=_
  rw [integral_prod _ hI']
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with z
  have hh (xs : Fin k→ℝ) : e.symm (z,xs)=Fin.cons z xs := by
    funext j
    refine Fin.cases ?_ (fun j'=>?_) j
    · rfl
    · change Fin.insertNth (α := fun _ : Fin (k+1)=>ℝ) 0 z xs j'.succ = xs j'
      simpa only [Fin.succAbove_zero] using
        (Fin.insertNth_apply_succAbove (α:=fun _ : Fin (k+1)=>ℝ) 0 z xs j')
  change (∫ xs,M (e.symm (z,xs)) ∂μ')=_
  simp_rw [hh]
  by_cases h1 : a<z ∧ z<b
  · simp only [h1,ite_true,M,effective_ordered_arm_window_cons,true_and,
      Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,effectiveOrderedArmMass]
    rw [←MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with xs
    rw [mul_ite,mul_zero]
  · have hh' (xs : Fin k→ℝ) :
        ¬EffectiveOrderedMarkWindow (Fin.cons z xs) (k+1) a b :=
      fun h=>h1 ⟨(effective_ordered_arm_window_cons z xs a b).mp h |>.1,
        (effective_ordered_arm_window_cons z xs a b).mp h |>.2.1⟩
    simp only [M,hh',ite_false,ite_eq_right h1,MeasureTheory.integral_zero]

theorem effective_ordered_phase_volume (k : ℕ) {S a b : ℝ}
    (ha : 0≤a) (hab : a≤b) (hb : b≤S) :
    effectiveOrderedArmMass (fun _ : Fin k=>volume.restrict (Icc (0:ℝ) S))
      (fun _ _=>(1:ℝ)) a b = (b-a)^k/(k.factorial:ℝ) := by
  induction k generalizing b with
  | zero =>
    simp [effectiveOrderedArmMass,EffectiveOrderedMarkWindow,EffectiveOrderedMarkPrefix,Measure.real]
  | succ k ih =>
    rw [effective_finite_ordered_arm_mass_succ _ _ (fun _=>measurable_const)
      (fun _ _=>by norm_num)]
    have hFn : (fun z=>if a<z ∧ z<b then (1:ℝ)*
        effectiveOrderedArmMass (fun _ : Fin k=>volume.restrict (Icc (0:ℝ) S))
          (fun _ _=>(1:ℝ)) a z else 0) =
        (Ioo a b).indicator (fun z=>
          effectiveOrderedArmMass (fun _ : Fin k=>volume.restrict (Icc (0:ℝ) S))
            (fun _ _=>(1:ℝ)) a z) := by
      funext z
      by_cases hs : z∈Ioo a b
      · rw [Set.indicator_of_mem hs,ite_eq_left (show a<z ∧ z<b from hs),one_mul]
      · rw [Set.indicator_of_notMem hs,ite_eq_right (show ¬(a<z ∧ z<b) from hs)]
    have hSub : Ioo a b ⊆ Icc 0 S := fun _ hz=>⟨ha.trans hz.1.le,hz.2.le.trans hb⟩
    rw [hFn,MeasureTheory.integral_indicator measurableSet_Ioo,Measure.restrict_restrict_of_subset hSub,
      ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hab]
    calc
      _ = ∫ z in a..b, (z-a)^k/(k.factorial:ℝ) := by
        apply intervalIntegral.integral_congr
        intro z hz
        rw [uIcc_of_le hab] at hz
        dsimp only
        exact ih hz.1 (hz.2.trans hb)
      _ = (b-a)^(k+1)/((k+1).factorial:ℝ) := by
        rw [intervalIntegral.integral_div,intervalIntegral.integral_comp_sub_right
          (f:=fun x : ℝ=>x^k) a,integral_pow,sub_self,zero_pow (by omega),sub_zero]
        push_cast [Nat.factorial_succ]
        rw [div_div]

#print axioms effective_ordered_phase_volume
end
end JSP960.TrueFourCycle
