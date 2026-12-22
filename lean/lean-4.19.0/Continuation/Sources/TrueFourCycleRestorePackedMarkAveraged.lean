module

public import TrueFourCycleRestoreActiveClockCalibration
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory Filter JSP960.BookPrivateCavity JSP960.BookSingleSurvival.OffPathTiming
open scoped BigOperators Classical
noncomputable section

theorem restore_homogeneous_mark_abs_window (D c t s : ℝ) (hD : 0<D)
    (hc : c∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1)
    (l : Finset (Fin 4)) (onL onR : Bool) :
    |restoreHomogeneousMarkScore l D c t s onL onR|≤7 := by
  let Q := benchmark D 1
  let v (i : Fin 4) := if i∈l then Q else 0
  let C (u : ℝ) := -(Q^2)*benchmark D u+2*c*Q*(benchmark D u)^2
  have hQ := restore_benchmark_unit_bounded D 1 hD zero_le_one
  have hV (i : Fin 4) : v i∈Icc (0:ℝ) 1 := by
    by_cases h : i∈l
    · simpa only [v,ite_eq_left h] using (show Q∈Icc (0:ℝ) 1 from ⟨hQ.1.le,hQ.2⟩)
    · simp [v,h]
  have hC (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : |C u|≤3 := by
    obtain ⟨h₀,h₁⟩ := restore_benchmark_unit_bounded D u hD hu.1
    have hQ2 : Q^2≤1 := by simpa using pow_le_pow_left₀ hQ.1.le hQ.2 2
    have hU2 : (benchmark D u)^2≤1 := by simpa using pow_le_pow_left₀ h₀.le h₁ 2
    refine (abs_add_le _ _).trans ?_
    rw [show -(Q^2)*benchmark D u=-(Q^2*benchmark D u) by ring,abs_neg,abs_of_nonneg (by positivity),
      abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc.1) hQ.1.le) (sq_nonneg _))]
    have hA : Q^2*benchmark D u≤1 := (mul_le_mul hQ2 h₁ h₀.le (by norm_num)).trans_eq (by norm_num)
    have hB : 2*c*Q*(benchmark D u)^2≤2 := calc
      _ ≤ (2*1*1)*1 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hc.2 (by norm_num)) hQ.2 hQ.1.le
        (by norm_num)) hU2 (by positivity) (by norm_num)
      _ = _ := by norm_num
    linarith only [hA,hB]
  have hS (i j : Fin 4) (u : ℝ) (hu : u∈Icc (0:ℝ) 1) (on : Bool) :
      |if on then C u*((v i-c)*(v j-c)) else 0|≤3 := by
    cases on
    · norm_num
    · simp only [ite_true,abs_mul (C u) ((v i-c)*(v j-c))]
      exact (mul_le_mul (hC u hu) (restore_centered_pair_abs_le c _ _ hc (hV i) (hV j))
        (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hJoint : |if onL && onR then Q^4*benchmark D (max t s) else 0|≤1 := by
    by_cases h : onL && onR
    · have hM := restore_benchmark_unit_bounded D (max t s) hD (ht.1.trans (le_max_left _ _))
      rw [ite_eq_left h,abs_of_nonneg (mul_nonneg (pow_nonneg hQ.1.le _) hM.1.le)]
      exact (mul_le_mul (by simpa using pow_le_pow_left₀ hQ.1.le hQ.2 4) hM.2 hM.1.le
        (by norm_num)).trans_eq (by norm_num)
    · simp [h]
  change |(if onL then C t*((v 2-c)*(v 3-c)) else 0)+
    (if onR then C s*((v 0-c)*(v 1-c)) else 0)+
    (if onL && onR then Q^4*benchmark D (max t s) else 0)|≤7
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (hS 2 3 t ht onL) (hS 0 1 s hs onR))) hJoint).trans_eq (by norm_num))

set_option maxHeartbeats 1150000 in
/-- From the exact per-clock product to the integrated signed model. The
    12000 coefficient is merely an envelope, not the leading constant. -/
theorem restore_packed_mark_averaged_calibration {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : RestorePorts→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    (u v : X→ℝ) (hu : Measurable u) (hv : Measurable v)
    (τ : ∀ᵐ x ∂μ,u x∈Icc (0:ℝ) 1 ∧ v x∈Icc (0:ℝ) 1)
    (l : Finset (Fin 4)) (D c ε : ℝ) (hD : 0<D) (hc : c∈Icc (0:ℝ) 1)
    (hcQ : c≤2*benchmark D 1) (hε : ε∈Icc (0:ℝ) (1/10)) (onL onR : Bool)
    (hU : onL=true → MeasurePreserving u μ clockMeasure)
    (hV : onR=true → MeasurePreserving v μ clockMeasure)
    (hUV : onL && onR → MeasurePreserving (fun z=>(u z,v z)) μ (clockMeasure.prod clockMeasure))
    (hKL : onL=true → restoreLeftPair⊆l) (hKR : onR=true → restoreRightPair⊆l)
    (hMissing : ∀ᵐ z : RestorePorts→ℝ ∂(Measure.pi ν),∀ i∉l,z (.inl i)=0)
    (hNull : ∀ i∉l,∀ t∈Icc (0:ℝ) 1,offLifetimeTail (ν (.inl i)) t=0)
    (hRel : ∀ i,∀ t∈Icc (0:ℝ) 1,((∃ a∈l,i=.inl a) ∨ i=.inr ()) →
      |offLifetimeTail (ν i) t-benchmark D t|≤ε*benchmark D t) :
    let P (z : X×(RestorePorts→ℝ)) :=
      restorePackedRimScore c (fun i=>decide (i∈l)) (fun i=>z.2 (.inl i))
        (z.2 (.inr ())) (u z.1) (v z.1) onL onR
    let f (i : Fin 4) := (if i∈l then benchmark D 1 else 0)-c
    let C := restoreHomogeneousSingleGate D c
    |(∫ z,P z ∂μ.prod (Measure.pi ν))-
      ((if onL then C*(f 2*f 3) else 0)+(if onR then C*(f 0*f 1) else 0)+
        (if onL && onR then restoreHomogeneousDiamondAmplitude D else 0))| ≤
      12000*ε*c^(4-l.card)*(benchmark D 1)^l.card*(Real.sqrt D)⁻¹+
        (if onL && onR then 4*c else 0) := by
  intro P f C
  let Q (x : X) := restoreHomogeneousMarkScore l D c (u x) (v x) onL onR
  let E (x : X) := (∫ z,P (x,z) ∂(Measure.pi ν))-Q x
  have hPm : Measurable P := restore_packed_score_measurable c (fun i=>decide (i∈l))
    (fun i (z : X × (RestorePorts → ℝ)) => z.2 (.inl i))
    (fun (z : X × (RestorePorts → ℝ)) => z.2 (.inr ()))
    (u∘Prod.fst) (v∘Prod.fst) onL onR
    (fun _=>(measurable_pi_apply _).comp measurable_snd)
    ((measurable_pi_apply _).comp measurable_snd) (hu.comp measurable_fst) (hv.comp measurable_fst)
  have hPi : Integrable P (μ.prod (Measure.pi ν)) := by
    refine (integrable_const (2:ℝ)).mono' hPm.aestronglyMeasurable
      (Eventually.of_forall fun z=>?_ )
    rw [Real.norm_eq_abs]
    have hPow : c^((Finset.univ \ l).card) ≤ 1 := pow_le_one₀ hc.1 hc.2
    have hBound : (2:ℝ) * c^((Finset.univ \ l).card) ≤ 2 :=
      (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ) ≤ 2)).trans_eq (mul_one _)
    exact (restore_packed_score_keeps_missing c l _ _ _ _ _ _ hc).trans hBound
  have hBQ : Measurable (benchmark D) := by unfold benchmark; fun_prop
  have hQm : Measurable Q := by
    unfold Q restoreHomogeneousMarkScore
    dsimp only
    have hL := hBQ.comp hu
    have hR := hBQ.comp hv
    have hZ := hBQ.comp (hu.max hv)
    cases onL <;> cases onR <;> simp only [Bool.true_and,Bool.false_and,Bool.false_eq_true,ite_true,ite_false] <;> fun_prop
  have hQi : Integrable Q μ := by
    refine (integrable_const (7:ℝ)).mono' hQm.aestronglyMeasurable ?_
    filter_upwards [τ] with x hx
    rw [Real.norm_eq_abs]
    exact restore_homogeneous_mark_abs_window D c (u x) (v x) hD hc hx.1 hx.2 l onL onR
  have hE : Integrable E μ := hPi.integral_prod_left.sub hQi
  have hCal : ∀ᵐ x ∂μ,|E x|≤
      (3000*ε*c^(4-l.card)*(benchmark D 1)^l.card)*
      ((if onL then benchmark D (u x) else 0)+(if onR then benchmark D (v x) else 0))+
      (if onL && onR then 4*c else 0) := by
    filter_upwards [τ] with x hx
    exact restore_packed_inner_calibrated ν l c D ε (u x) (v x) onL onR
      hD hc hcQ hε hx.1 hx.2 hKL hKR hMissing hNull hRel
  have hM := restore_active_clock_relative_integrated μ u v E D
    (3000*ε*c^(4-l.card)*(benchmark D 1)^l.card) (if onL && onR then 4*c else 0)
    hD (by have h₁ := hε.1; have h₂ := hc.1; have h₃ := (benchmark_pos hD.le zero_le_one).le; positivity)
    onL onR hU hV hE hCal
  have hQI := restore_homogeneous_mark_score_mean μ u v l D c hD onL onR hU hV hUV
  unfold E at hM
  rw [integral_sub hPi.integral_prod_left hQi,←integral_prod P hPi,hQI] at hM
  exact hM.trans_eq (by ring)

end
end JSP960.TrueFourCycle
