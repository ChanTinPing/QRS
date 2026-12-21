module

public import TrueFourCycleEffectivePathMarginals
@[expose] public section

/-! Each effective probe is a measurable 0/1 readout of finitely many
possibly heterogeneous clock coordinates. Finite covariance expansion
therefore needs no supplementary integrability input for path probes. -/
namespace JSP960.TrueFourCycle
open MeasureTheory
noncomputable section

theorem effectivePathProbe_eq_zero_or_one (k : ℕ) (ls : List EffectivePathStep) (t : ℝ) :
    effectivePathProbe k ls t = 0 ∨ effectivePathProbe k ls t = 1 := by
  induction k generalizing ls t with
  | zero => exact Or.inr rfl
  | succ k ih =>
      cases ls with
      | nil => exact Or.inl rfl
      | cons e ls =>
        rcases ih ls e.mark with h|h
        · exact Or.inl (by simp only [effectivePathProbe,h,mul_zero])
        · cases he : e.eligible t <;> simp [effectivePathProbe,h,he,pathBoolWeight]

private theorem path_bit_mul_zero_or_one (u : Bool) (v : ℝ)
    (hv : v = 0 ∨ v = 1) :
    pathBoolWeight u*v = 0 ∨ pathBoolWeight u*v = 1 := by
  rcases hv with hv|hv <;> cases u <;> norm_num [hv,pathBoolWeight]

theorem effectiveLeftTerm_eq_zero_or_one (L k : ℕ) (t : ℝ) (x : EffectivePathKey → ℝ) :
    effectiveLeftTerm L k t x = 0 ∨ effectiveLeftTerm L k t x = 1 :=
  path_bit_mul_zero_or_one _ _ (effectivePathProbe_eq_zero_or_one _ _ _)

theorem effectiveRightTerm_eq_zero_or_one (L k : ℕ) (t : ℝ) (x : EffectivePathKey → ℝ) :
    effectiveRightTerm L k t x = 0 ∨ effectiveRightTerm L k t x = 1 :=
  path_bit_mul_zero_or_one _ _ (effectivePathProbe_eq_zero_or_one _ _ _)

private def keyStep (x : EffectivePathKey → ℝ)
    (R : EffectivePathKey × EffectivePathKey × EffectivePathKey) : EffectivePathStep :=
    ⟨x R.1,x R.2.1,x R.2.2⟩

private theorem path_probe_measurable_keys {Ω : Type*} [MeasurableSpace Ω]
    (x : Ω → EffectivePathKey → ℝ) (hx : ∀ i, Measurable (fun ω => x ω i))
    (k : ℕ) (rs : List (EffectivePathKey × EffectivePathKey × EffectivePathKey))
    (t : Ω → ℝ) (ht : Measurable t) :
    Measurable (fun ω => effectivePathProbe k (rs.map (keyStep (x ω))) (t ω)) := by
  induction k generalizing rs t with
  | zero => exact measurable_const
  | succ k ih =>
    cases rs with
    | nil => exact measurable_const
    | cons R rs =>
      change Measurable (fun ω => pathBoolWeight ((keyStep (x ω) R).eligible (t ω)) *
        effectivePathProbe k (rs.map (keyStep (x ω))) (x ω R.1))
      refine Measurable.mul ?_ (ih rs _ (hx R.1))
      have hm : MeasurableSet {ω : Ω | x ω R.1 < t ω ∧ x ω R.1 < x ω R.2.1 ∧
          x ω R.1 < x ω R.2.2} :=
        (measurableSet_lt (hx R.1) ht).inter
          ((measurableSet_lt (hx R.1) (hx R.2.1)).inter (measurableSet_lt (hx R.1) (hx R.2.2)))
      simpa [keyStep,EffectivePathStep.eligible,pathBoolWeight] using
        (Measurable.ite hm (measurable_const : Measurable (fun _ : Ω => (1:ℝ)))
          (measurable_const : Measurable (fun _ : Ω => (0:ℝ))))

theorem measurable_effectiveLeftTerm {Ω : Type*} [MeasurableSpace Ω]
    (x : Ω → EffectivePathKey → ℝ) (hx : ∀ i, Measurable (fun ω => x ω i))
    (L k : ℕ) (s : ℝ) : Measurable (fun ω => effectiveLeftTerm L k s (x ω)) := by
  let rs : List (EffectivePathKey × EffectivePathKey × EffectivePathKey) :=
    List.ofFn (fun j : Fin L => ((1,j.val),(0,j.succ.val),(2,j.val)))
  have hS (ω : Ω) : (SeparatedEffectivePath.ofTape L (x ω)).leftSteps =
      rs.map (keyStep (x ω)) := by
    simp only [rs,List.map_ofFn,Function.comp_apply,SeparatedEffectivePath.leftSteps,keyStep,SeparatedEffectivePath.ofTape]
    rfl
  unfold effectiveLeftTerm
  dsimp only
  simp_rw [hS]
  apply Measurable.mul _ (path_probe_measurable_keys x hx k rs (fun _ => s) measurable_const)
  simpa [SeparatedEffectivePath.ofTape,pathBoolWeight] using
    (Measurable.ite (measurableSet_lt (measurable_const : Measurable (fun _ : Ω => s)) (hx (0,0)))
      (measurable_const : Measurable (fun _ : Ω => (1:ℝ)))
      (measurable_const : Measurable (fun _ : Ω => (0:ℝ))))

theorem measurable_effectiveRightTerm {Ω : Type*} [MeasurableSpace Ω]
    (x : Ω → EffectivePathKey → ℝ) (hx : ∀ i, Measurable (fun ω => x ω i))
    (L k : ℕ) (s : ℝ) : Measurable (fun ω => effectiveRightTerm L k s (x ω)) := by
  let rs : List (EffectivePathKey × EffectivePathKey × EffectivePathKey) :=
    List.ofFn (fun j : Fin L => ((1,j.rev.val),(0,j.rev.castSucc.val),(2,j.rev.val)))
  have hS (ω : Ω) : (SeparatedEffectivePath.ofTape L (x ω)).rightSteps =
      rs.map (keyStep (x ω)) := by
    simp only [rs,List.map_ofFn,Function.comp_apply,SeparatedEffectivePath.rightSteps,keyStep,SeparatedEffectivePath.ofTape]
    rfl
  unfold effectiveRightTerm
  dsimp only
  simp_rw [hS]
  apply Measurable.mul _ (path_probe_measurable_keys x hx k rs (fun _ => s) measurable_const)
  simpa [SeparatedEffectivePath.ofTape,pathBoolWeight] using
    (Measurable.ite (measurableSet_lt (measurable_const : Measurable (fun _ : Ω => s)) (hx (0,L)))
      (measurable_const : Measurable (fun _ : Ω => (1:ℝ)))
      (measurable_const : Measurable (fun _ : Ω => (0:ℝ))))

theorem measurable_extendEffectiveKeyRead (Z : Finset EffectivePathKey)
    (i : EffectivePathKey) : Measurable (fun x : Z → ℝ => extendEffectiveKeyRead Z x i) := by
  by_cases h : i ∈ Z
  · simpa only [extendEffectiveKeyRead,dif_pos h] using measurable_pi_apply
      (X := fun _ : Z => ℝ) (⟨i,h⟩ : Z)
  · simpa only [extendEffectiveKeyRead,dif_neg h] using
      (measurable_const : Measurable (fun _ : Z → ℝ => (0:ℝ)))

theorem integrable_effective_path_bit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) (h01 : ∀ x, f x = 0 ∨ f x = 1) : Integrable f μ := by
  apply Integrable.mono' (integrable_const (1:ℝ)) hf.aestronglyMeasurable
  filter_upwards [] with x
  rcases h01 x with h|h <;> rw [h] <;> norm_num

end
end JSP960.TrueFourCycle
