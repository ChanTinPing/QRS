module

public import SATEnergyFixedWindowClauseEntry
@[expose] public section

/-! A clause bound after fixing an arbitrary entrance-event test,
before moving the entrance position. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest


theorem cls_m {k : ℕ} (P : RootGate) {G : Fin k → UnitProbe} (h : ∀ j, Measurable (G j)) :
    Measurable (clsGate k P G) := by
  have hm : Measurable (clauseGate k P) :=
    (measurable_of_countable _).comp (actualClauseNamedRead_measurable 0)
  exact Measurable.ite (hm.eq measurable_const).setOf
    (trueClauseProduct_measurable (fun j => extendProbe_measurable h j.val)) measurable_const
theorem cls_b {k : ℕ} (P : RootGate) (G : Fin k → UnitProbe) (w) :
    clsGate k P G w ∈ Set.Icc (0:ℝ) 1 := by
  unfold clsGate retain
  split
  · exact trueClauseProduct_unit _ w
  · exact ⟨le_rfl,zero_le_one⟩
theorem cost3_b (t : Cyl) (i : Fin 3) (w : SignedClauseWorld) :
    cost3 t i w ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun _ => (testPair_b _ _).1),?_⟩
  have hm : Measurable (fun z => testPair t (resident w i z)) :=
    ((testPair_m t).comp (resident_m i)).comp (measurable_const.prodMk measurable_id)
  have hu := integral_mono (bounded (ν:=stack.prod stack) hm (fun z => testPair_b _ _))
    (integrable_const (1:ℝ)) (fun z => (testPair_b _ _).2)
  simpa [cost3] using hu

theorem native_gate {k : ℕ} (P : RootGate) (T : Fin k → Cyl) (G : Fin k → UnitProbe)
    (hG : ∀ j, Measurable (G j)) (h : ∀ j, VRule (T j) (G j))
    (i : Fin 3) (B : Set SignedClauseWorld) (hs : Stable B) (hb : MeasurableSet B) :
    (∫ w in B,cost3 (.openWord k P T) i w ∂actualClauseSignedWordBase) ≤
      ∫ w in B,clsGate k P G (w,i.val) ∂actualClauseSignedWordBase := by
  let _ := base_prob
  have hm : Measurable (clauseGate k P) :=
    (measurable_of_countable _).comp (actualClauseNamedRead_measurable 0)
  have hi : Measurable (gate3 k P i) := hm.comp (measurable_id.prodMk measurable_const)
  have hv : Measurable (value3 P T i) := Measurable.ite (hi.eq measurable_const).setOf
    (Finset.measurable_prod _ fun j _ => (intVar_m _).comp (input_m j)) measurable_const
  have hu (w) : value3 P T i w ∈ Set.Icc (0 : ℝ) 1 := by
    unfold value3;split
    · exact ⟨Finset.prod_nonneg (fun _ _ => (intVar_b _ _).1),
        Finset.prod_le_one₀ (fun _ _ => (intVar_b _ _).1) (fun _ _ => (intVar_b _ _).2)⟩
    simp
  have hi' := bounded (ν:=actualClauseSignedWordBase) hv hu
  have hr : Integrable (fun w => clsGate k P G (w,i.val)) actualClauseSignedWordBase :=
    bounded ((cls_m P hG).comp (measurable_id.prodMk measurable_const)) (fun _ => cls_b _ _ _)
  refine (integral_mono (bounded (cost3_m _ _) (cost3_b _ _)).integrableOn hi'.integrableOn
    (cost3_le P T i)).trans ?_
  rw [← integral_indicator hb,← integral_indicator hb]
  refine compare_given_sign (hi'.indicator hb) (indicator_nonneg (fun _ _ => (hu _).1))
    (hr.indicator hb) (indicator_nonneg (fun _ _ => (cls_b _ _ _).1)) ?_
  filter_upwards [masked_average T P i B hs,ae_all_iff.mpr h] with p hp hh
  filter_upwards [hp,ae_all_iff.mpr hh] with r hr ha
  intro s
  rw [hr s]
  by_cases hm' : ((p,r),s) ∈ B
  · rw [Set.indicator_of_mem hm',Set.indicator_of_mem hm']
    unfold clsGate gate3 retain
    split
    · exact product3_le T G i _ (fun j => ha j s)
    exact le_rfl
  · rw [Set.indicator_of_notMem hm',Set.indicator_of_notMem hm']

#print axioms native_gate
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
