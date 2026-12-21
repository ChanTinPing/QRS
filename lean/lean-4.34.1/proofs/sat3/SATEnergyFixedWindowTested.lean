module

public import SATEnergyFixedWindowInquiry
@[expose] public section

/-! Test on the incoming edge, not on its descendants. It is enough to
compare integrated single-step readings over arbitrary public events.
The test detecting a failure is itself public; no countable generating
family has to be chosen after the event is known. -/
noncomputable section
open scoped Classical ENNReal MeasureTheory ProbabilityTheory
open MeasureTheory Filter Set
set_option Elab.async false
set_option maxHeartbeats 370000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

section
variable {Ω : Type} [M : MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {a : Ω → SignedLiteralStream} {f : Ω → ℝ} {g : UnitProbe}

omit M in
theorem stream_sub : Measurable[Visible a] a := by
  apply Measurable.subtype_mk
  exact Measurable.of_comap_le le_rfl

theorem projected_integral (ha : Measurable a) (hf : Integrable f ν) (h : Projects ν a f g)
    {S : Set SignedLiteralStream} (hS : MeasurableSet S) :
    (∫ w in a ⁻¹' S, f w ∂ν) = ∫ w in a ⁻¹' S, (g (a w)).val ∂ν := by
  have hl : Visible a ≤ M := (measurable_subtypeVal.comp ha).comap_le
  have hm : MeasurableSet[Visible a] (a ⁻¹' S) := stream_sub hS
  exact (setIntegral_condExp hl hf hm).symm.trans
    (integral_congr_ae (ae_restrict_of_ae h.2.symm))

theorem test_le (ha : Measurable a) (hf : Integrable f ν) (hg : Measurable g)
    (h : ∀ S : Set SignedLiteralStream, MeasurableSet S →
      (∫ w in a ⁻¹' S, f w ∂ν) ≤ ∫ w in a ⁻¹' S, (g (a w)).val ∂ν) :
    ν[f | Visible a] ≤ᵐ[ν] fun w => (g (a w)).val := by
  let c := ν[f | Visible a]
  let b := fun w => (g (a w)).val
  have hc : Measurable[Visible a] c := stronglyMeasurable_condExp.measurable
  have hb : Measurable[Visible a] b := measurable_subtypeVal.comp (hg.comp stream_sub)
  have hE : MeasurableSet[Visible a] {w | b w < c w} := by
    let _ : MeasurableSpace Ω := Visible a
    exact (hb.lt hc).setOf
  have hu : Visible a ≤ M := (measurable_subtypeVal.comp ha).comap_le
  let E := {w | b w < c w}
  have he : MeasurableSet E := hu _ hE
  have hb' : Integrable b ν := bounded (measurable_subtypeVal.comp (hg.comp ha))
    (fun w => (g (a w)).property)
  have hc' : Integrable c ν := integrable_condExp
  have hcomp : (∫ w in E,c w ∂ν) ≤ ∫ w in E,b w ∂ν := by
    refine (setIntegral_condExp hu hf hE).le.trans ?_
    obtain ⟨T,hT,hT'⟩ := hE
    have hs : E = a ⁻¹' (Subtype.val ⁻¹' T) := hT'.symm
    change (∫ w in E, f w ∂ν) ≤ ∫ w in E,b w ∂ν
    rw [hs]
    exact h _ (hT.preimage measurable_subtypeVal)
  let F := E.indicator (c - b)
  have hF : 0 ≤ F := by
    intro w
    by_cases hw : w ∈ E
    · change (0:ℝ) ≤ E.indicator (c-b) w
      rw [Set.indicator_of_mem hw,Pi.sub_apply]
      exact sub_nonneg.mpr (le_of_lt (show b w < c w from hw))
    · exact le_of_eq (Set.indicator_of_notMem hw (c-b)).symm
  have hz : ∫ w,F w ∂ν = 0 := by
    refine le_antisymm ?_ (integral_nonneg hF)
    unfold F
    rw [integral_indicator he]
    simp only [Pi.sub_apply]
    rw [integral_sub hc'.integrableOn hb'.integrableOn]
    exact sub_nonpos.mpr hcomp
  have heq := (integral_eq_zero_iff_of_nonneg hF ((hc'.sub hb').indicator he)).mp hz
  filter_upwards [heq] with w hw
  change c w ≤ b w
  by_contra! hn
  have hwE : w ∈ E := hn
  change E.indicator (c-b) w = 0 at hw
  rw [Set.indicator_of_mem hwE,Pi.sub_apply] at hw
  exact (sub_pos.mpr hn).ne' hw

end

def Tested (f : Bool → LiteralEdgeWorld → ℝ) (g : UnitProbe) : Prop :=
  ∀ s, ∀ S : Set SignedLiteralStream, MeasurableSet S →
    (∫ w in view s ⁻¹' S, f s w ∂rootedClauseWarningLaw) ≤
      ∫ w in view s ⁻¹' S, (g (view s w)).val ∂rootedClauseWarningLaw

theorem tested_bill {f : Bool → LiteralEdgeWorld → ℝ} {g : UnitProbe}
    (hf : ∀ s,Measurable (f s)) (hb : ∀ s w, f s w ∈ Set.Icc (0:ℝ) 1)
    (hg : Measurable g) (h : Tested f g) : Billed f g := by
  intro s
  have hu (w) : ‖f s w‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hb s w).1]
    exact (hb s w).2
  filter_upwards [bill_cond (hf s) hu s,
    test_le (view_m s) (bounded (hf s) (hb s)) hg (h s)] with w hw hh
  exact hw.le.trans hh

theorem one_bill : Billed (fun _ _ => 1) (fun _ => ⟨1,zero_le_one,le_rfl⟩) := by
  apply tested_bill (fun _ => measurable_const) (fun _ _ => ⟨zero_le_one,le_rfl⟩) measurable_const
  exact fun _ _ _ => le_rfl

def VariableTransfer : Prop :=
  ∀ (k : ℕ) (P : RootGate) (T : Fin k → Cyl) (G : Fin k → UnitProbe) (g : UnitProbe),
    (∀ j, Measurable (G j)) → (∀ j, Billed (askC (T j)) (G j)) →
    Projects actualVariableNamedWorldLaw actualVariableNamedStream (varGate k P G) g →
    Tested (askV (.openWord k P T)) g
def ClauseTransfer : Prop :=
  ∀ (k : ℕ) (P : RootGate) (T : Fin k → Cyl) (G : Fin k → UnitProbe) (g : UnitProbe),
    (∀ j, Measurable (G j)) → (∀ j, VRule (T j) (G j)) →
    Projects actualClauseNamedWorldLaw actualClauseNamedStream (clsGate k P G) g →
    Tested (askC (.openWord k P T)) g
def experiment : Bool → Cyl → Bool → LiteralEdgeWorld → ℝ
  | false => askV
  | true => askC

theorem all_billed (hv : VariableTransfer) (hc : ClauseTransfer) {t b g} (h : Law t b g) :
    Billed (experiment b t) g := by
  induction h with
  | any b =>
    cases b <;> simp only [experiment]
    · have he : askV .any = fun _ _ => 1 := by
        funext s w
        simp [askV,integralVar,event,accept]
      rw [he]
      exact one_bill
    · have he : askC .any = fun _ _ => 1 := by
        funext s w
        simp [askC,testPair,accept]
      rw [he]
      exact one_bill
  | variableNode k P T G g child rule ih =>
    exact tested_bill (askV_m _) (askV_b _) rule.1
      (hv k P T G g (fun i => (child i).measurable) ih rule)
  | clauseNode k P T G g child rule ih =>
    exact tested_bill (askC_m _) (askC_b _) rule.1
      (hc k P T G g (fun i => (child i).measurable) (fun i => to_local _ _ (ih i)) rule)

theorem realize_two_steps (hv : VariableTransfer) (hc : ClauseTransfer)
    (p : Redraw.PriceOffer newDraw) : Boundary.Realization 0 := by
  have hLocal : ∀ (t : Cyl) (g : UnitProbe), Law t false g → VRule t g := by
    intro t g h
    have hBill : Billed (askV t) g := all_billed hv hc (b := false) h
    exact to_local t g hBill
  exact physical_from_variable hLocal p

#print axioms realize_two_steps
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
