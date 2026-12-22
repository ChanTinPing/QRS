module

public import TrueFourCycleNativeDynamicRetainedRows
public import TrueFourCycleNativeWeightedPinBridge
public import Mathlib.MeasureTheory.Measure.WithDensity
@[expose] public section

/-! One factorial for the union of old and new pinned coordinates.
The measured old marginal may already be subprobabilistic
and tilted; the allowed late domain is sliced by those old pins. -/
namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.BookPrivateCavity JSP960.BookSingleSurvival.OffPathTiming
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section

private theorem finite_pi_clock_instance_eq {I : Type*} (a b : Fintype I) :
    @Measure.pi I (fun _=>ℝ) a _ (fun _=>clockMeasure) =
    @Measure.pi I (fun _=>ℝ) b _ (fun _=>clockMeasure) := by
  cases Subsingleton.elim a b
  rfl

set_option maxHeartbeats 2300000 in
theorem mixed_measured_pin_simplex_payment
    {Y : Type*} [MeasurableSpace Y] (θ : Measure Y)
    {m : ℕ} (old new : Finset (Fin m)) (hDis : Disjoint old new)
    (D : ℝ) (hD : 0<D) (β₀ β₁ : ℝ≥0∞) (lateMass : Y→ℝ≥0∞) :
    let O := {j : Fin m // j∈old}
    let F := {j : Fin m // j∉old}
    let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m=>ℝ) (fun j=>j∈old)
    let μO := Measure.pi (fun _ : O=>clockMeasure)
    let μF := Measure.pi (fun _ : F=>clockMeasure)
    let u (x : O→ℝ) := β₀*∏ j : O,weightENN D (x j)
    let v (x : F→ℝ) := β₁*∏ j : F,if j.val∈new then weightENN D (x j) else 1
    let A := {z : (O→ℝ)×(F→ℝ) | StrictMono (split.symm z) ∧
      ∀ j,split.symm z j∈Icc (0:ℝ) 1}
    ∀ pin : Y→(O→ℝ),Measurable pin →
      Measure.map pin θ≤μO.withDensity u →
      (∀ x,lateMass x≤∫⁻ t in Prod.mk (pin x) ⁻¹' A,v t ∂μF) →
    (∫⁻ x,lateMass x ∂θ)≤
      (β₀*β₁*(ENNReal.ofReal (1+2*D))^((Finset.univ \ (old∪new)).card)) *
        ((ENNReal.ofReal (paidWindowMass D 1))^m * (m.factorial : ℝ≥0∞)⁻¹) := by
  classical
  intro O F split μO μF u v A pin hPin hOld hLate
  let μ : Measure (Fin m→ℝ) := Measure.pi (fun _ : Fin m=>clockMeasure)
  let J : Set (Fin m→ℝ) := {x | StrictMono x}
  let U : Set (Fin m→ℝ) := {x | ∀ j,x j∈Icc (0:ℝ) 1}
  let w (x : Fin m→ℝ) := ∏ j,weightENN D (x j)
  let skip := Finset.univ \ (old∪new)
  let K := ENNReal.ofReal (1+2*D)
  have hJ : MeasurableSet J := by
    change MeasurableSet {x : Fin m → ℝ | StrictMono x}
    simp only [StrictMono,ofPred_forall]
    apply MeasurableSet.iInter
    intro a
    apply MeasurableSet.iInter
    intro b
    by_cases h : a < b
    · simpa [h] using measurableSet_lt
        (measurable_pi_apply a : Measurable (fun x : Fin m → ℝ => x a)) (measurable_pi_apply b)
    · simp [h]
  have hU : MeasurableSet U := by
    change MeasurableSet {x : Fin m→ℝ | ∀ j,x j∈Icc (0:ℝ) 1}
    rw [ofPred_forall]
    exact MeasurableSet.iInter (fun j=>measurable_pi_apply j measurableSet_Icc)
  have hA : MeasurableSet A := split.symm.measurable (hJ.inter hU)
  have huv : Measurable u ∧ Measurable v := by
    constructor
    · apply measurable_const.mul
      exact Finset.measurable_prod _ (fun j _=>(weightENN_measurable D).comp (measurable_pi_apply j))
    · apply measurable_const.mul
      apply Finset.measurable_prod
      intro j _
      by_cases h : j.val∈new
      · simpa only [h,ite_true,Function.comp_def] using (weightENN_measurable D).comp (measurable_pi_apply j)
      · simp [h]
  obtain ⟨hu,hv⟩ := huv
  have hP : MeasurePreserving split μ (μO.prod μF) :=
    ⟨split.measurable, by
      have hp := (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m=>clockMeasure) (fun j=>j∈old)).map_eq
      convert hp using 1
      congr 1; exact finite_pi_clock_instance_eq _ _⟩
  have hBound := mixed_late_integral_via_actual_old_pin_density θ μO μF pin hPin u hu v hv hOld A hA lateMass hLate
  refine hBound.trans ?_
  rw [prod_withDensity hu hv,withDensity_apply _ hA,←hP.map_eq,
    ←lintegral_indicator hA]
  have hBMeas : Measurable (fun z : (O→ℝ)×(F→ℝ) => u z.1*v z.2) :=
    (hu.comp measurable_fst).mul (hv.comp measurable_snd)
  rw [lintegral_map (hBMeas.indicator hA) split.measurable]
  have hInd : (A.indicator (fun z : (O→ℝ)×(F→ℝ) => u z.1*v z.2) ∘ split) =
      (J∩U).indicator (fun x=>u (split x).1*v (split x).2) := by
    funext x
    have heq : split x∈A ↔ x∈J∩U := by
      change (StrictMono (split.symm (split x)) ∧ ∀ j,split.symm (split x) j∈Icc (0:ℝ) 1) ↔ _
      rw [split.symm_apply_apply]
      rfl
    by_cases h : x∈J∩U
    · simp [Function.comp_apply,Set.indicator_of_mem h,Set.indicator_of_mem (heq.mpr h)]
    · simp [Function.comp_apply,Set.indicator_of_notMem h,Set.indicator_of_notMem (fun hz=>h (heq.mp hz))]
  change (∫⁻ x,((A.indicator (fun z=>u z.1*v z.2)) ∘ split) x ∂μ)≤_
  rw [hInd]
  have hNext : ∀ x, (J∩U).indicator (fun x=>u (split x).1*v (split x).2) x ≤
      J.indicator (fun x=>β₀*β₁*K^skip.card * w x) x := by
    intro x
    by_cases h : x∈J∩U
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem h.1]
      have hPay : (1:ℝ≥0∞)≤K^skip.card * ∏ j∈skip,weightENN D (x j) := by
        rw [←Finset.prod_const,←Finset.prod_mul_distrib]
        simpa only [Finset.prod_const_one] using
          (Finset.prod_le_prod (s:=skip) (f:=fun _=>(1:ℝ≥0∞))
            (fun j _=>paid_weight_omitted_cost D hD.le (h.2 j)))
      have h₀ : (∏ j : O,weightENN D ((split x).1 j)) = ∏ j∈old,weightENN D (x j) :=
        (Finset.prod_subtype old (fun _=>Iff.rfl) (fun i=>weightENN D (x i))).symm
      have h₁ : (∏ j : F,if j.val∈new then weightENN D ((split x).2 j) else 1) =
          ∏ j∈new,weightENN D (x j) := by
        rw [←Finset.prod_filter]
        apply Finset.prod_bij (fun j _=>j.val)
        · intro j hj
          exact (Finset.mem_filter.mp hj).2
        · intro a ha b hb h
          exact Subtype.ext h
        · intro j hj
          exact ⟨⟨j,fun ho=>Finset.disjoint_left.mp hDis ho hj⟩,by simpa, rfl⟩
        · intro j _
          rfl
      change (β₀*(∏ j : O,weightENN D ((split x).1 j))) *
        (β₁*(∏ j : F,if j.val∈new then weightENN D ((split x).2 j) else 1))≤_
      rw [h₀,h₁]
      have hSplit : (∏ j∈skip,weightENN D (x j)) *
          (∏ j∈old,weightENN D (x j)) * (∏ j∈new,weightENN D (x j)) = w x := by
        rw [mul_assoc,←Finset.prod_union hDis]
        exact Finset.prod_sdiff (Finset.subset_univ _)
      calc
        _ ≤ ((β₀*(∏ j∈old,weightENN D (x j))) * (β₁*(∏ j∈new,weightENN D (x j)))) *
            (K^skip.card * ∏ j∈skip,weightENN D (x j)) := by
          simpa only [mul_one] using mul_le_mul_right hPay
            ((β₀*(∏ j∈old,weightENN D (x j))) * (β₁*(∏ j∈new,weightENN D (x j))))
        _ = _ := by rw [←hSplit]; ac_rfl
    · rw [Set.indicator_of_notMem h]
      exact zero_le
  refine (lintegral_mono hNext).trans_eq ?_
  have hW : Measurable w := Finset.measurable_prod _ (fun j _=>
    (weightENN_measurable D).comp (measurable_pi_apply j))
  have hEq : μ.withDensity w=Measure.pi (fun _ : Fin m=>clockMeasure.withDensity (weightENN D)) := by
    apply pi_fin_withDensity (fun _=>ℝ) (fun _=>clockMeasure) (fun _=>weightENN D)
    · intro i; exact weightENN_measurable D
    · intro i; rw [unit_paid_pair_weight_marginal D hD]; exact ENNReal.ofReal_ne_top
  rw [lintegral_indicator hJ,lintegral_const_mul _ hW,←withDensity_apply _ hJ,hEq,unit_paid_pair_weight_ordered_pay D hD m]

end
end JSP960.TrueFourCycle

