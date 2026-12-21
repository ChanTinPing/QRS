module

public import ERReportMacro
@[expose] public section

/-! A coordinate with nonzero posterior mass has a contributing
physical star word. Thus a deterministic function of the reported
children is itself known from a fixed posterior. -/
noncomputable section
namespace Response.ERLower.ReportFixed
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro
open scoped Classical ENNReal

variable {A J : Type} [Fintype A] [Fintype J] [DecidableEq J] {d : ℝ} {k l : ℕ}

def Reveals {X : Type} (Γ : Channel A) (key : A → X) : Prop :=
  ∀ᵐ q ∂Γ.toMeasure, ∀ a b, q.val a ≠ 0 → q.val b ≠ 0 → key a = key b

theorem factory_witness (p : Probe.Law A) (rev : A → A)
    (π : Probe.Law (J → A)) (i : J) (y : OtherPorts i → Posterior A) (a : A)
    (h : factoryRaw p rev π i y a ≠ 0) :
    ∃ w, π.w w ≠ 0 ∧ w i = a ∧ ∀ j : OtherPorts i, (y j).val (rev (w j.val)) ≠ 0 := by
  change (∑ w, (if w i = a then π.w w else 0)*reportWord p rev w i y) ≠ 0 at h
  obtain ⟨w,_,hw⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hw,hq⟩ := mul_ne_zero_iff.mp hw
  by_cases e : w i = a
  · rw [ite_eq_left e] at hw
    refine ⟨w,hw,e,?_⟩
    intro j hj
    exact hq (prod_eq_zero (mem_univ j) (by rw [hj,zero_div]))
  simp [e] at hw

theorem rows_reveal {X : Type} (Γ : Channel A) (key : A → X)
    (h : Reveals Γ key) (I : Type) [Fintype I] :
    ∀ᵐ y ∂(ProbabilityMeasure.pi (fun _ : I => Γ)).val,
      ∀ j : I, ∀ a b, (y j).val a ≠ 0 → (y j).val b ≠ 0 → key a = key b := by
  apply ae_all_iff.mpr
  intro j
  exact (Measure.tendsto_eval_ae_ae (μ:=fun _ : I => Γ.toMeasure) (i:=j)).eventually h

theorem reveal_step (hd : 0 < d) (π : Stars l A k) (rev : A → A)
    (Γ : Channel A) (fallback : Posterior A) (fix : Γ.toMeasure = macroUpdate hd π rev fallback Γ)
    {X Y : Type} (key : A → X) (out : A → Y) (known : Reveals Γ key)
    (step : ∀ t : FactoryPort l, ∀ u v, (tagWord π t.1).w u ≠ 0 →
      (tagWord π t.1).w v ≠ 0 →
      (∀ j : OtherPorts t.2, key (rev (u j.val)) = key (rev (v j.val))) →
        out (u t.2) = out (v t.2)) : Reveals Γ out := by
  unfold Reveals
  rw [ae_all_iff]
  intro a
  rw [ae_all_iff]
  intro b
  by_cases eq : out a = out b
  · exact Eventually.of_forall fun _ _ _ => eq
  have meas : MeasurableSet {q : Posterior A | q.val a ≠ 0 → q.val b ≠ 0 → out a = out b} := by
    have e : {q : Posterior A | q.val a ≠ 0 → q.val b ≠ 0 → out a = out b} =
        {q | q.val a = 0} ∪ {q | q.val b = 0} := by
      ext q
      simp only [Set.mem_ofPred,Set.mem_union,eq]
      tauto
    rw [e]
    exact (measurableSet_eq_fun (coordinates a).continuous.measurable measurable_const).union
      (measurableSet_eq_fun (coordinates b).continuous.measurable measurable_const)
  rw [fix,macroUpdate,updateMeasure,ae_finsetSum_measure_iff]
  intro t _
  apply Measure.ae_smul_measure
  unfold starPush
  apply (ae_map_iff (posterior_measurable _ _ _).aemeasurable meas).mpr
  apply (ae_withDensity_iff (starMass_continuous _).measurable.ennreal_ofReal).mpr
  filter_upwards [rows_reveal Γ key known (OtherPorts t.2)] with y hy
  intro hm ha hb
  have nz : starMass (macroRaw hd π rev t) y ≠ 0 := by
    intro hz
    exact hm (by rw [hz,ENNReal.ofReal_zero])
  have raw (s : A) (hs : (posterior (macroRaw hd π rev t)
      (macroRaw_nonneg hd π rev t) fallback y).val s ≠ 0) :
      macroRaw hd π rev t y s ≠ 0 := by
    intro h
    exact hs (by rw [posterior_apply,ite_eq_right nz,h,zero_div])
  obtain ⟨u,hu,ua,ur⟩ := factory_witness _ _ _ _ _ _ (raw a ha)
  obtain ⟨v,hv,vb,vr⟩ := factory_witness _ _ _ _ _ _ (raw b hb)
  rw [← ua,← vb]
  exact step t u v hu hv fun j => hy j _ _ (ur j) (vr j)

#print axioms reveal_step
end Response.ERLower.ReportFixed
