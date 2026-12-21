module

public import SATEnergyActualChildDecodeProduct
@[expose] public section

/-! The variable word reports each adjacent clause's single warning,
not the two hidden incoming warnings that produced it. Accordingly
condition on the **conjunction** of each true child pair, preserving
independence across clauses but not claiming it inside the pair. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter
namespace Response.SATModel.EnergyBridge

abbrev PhysicalClauseIndex (p : WholeHalf) := Σ s : Bool, Fin (actualArm p s).1

def leftPhysicalChild (p : WholeHalf) (c : PhysicalClauseIndex p) : PhysicalChildIndex p :=
  ⟨c.1,c.2,false⟩
def rightPhysicalChild (p : WholeHalf) (c : PhysicalClauseIndex p) : PhysicalChildIndex p :=
  ⟨c.1,c.2,true⟩

def splitPhysicalChild (p : WholeHalf) : (PhysicalClauseIndex p ⊕ PhysicalClauseIndex p) ≃ PhysicalChildIndex p where
  toFun := Sum.elim (leftPhysicalChild p) (rightPhysicalChild p)
  invFun c := if c.2.2 then Sum.inr ⟨c.1,c.2.1⟩ else Sum.inl ⟨c.1,c.2.1⟩
  left_inv c := by rcases c with c|c <;> rfl
  right_inv c := by rcases c with ⟨s,j,b⟩; cases b <;> rfl

def groupPhysicalChild (p : WholeHalf) (r : ChildHistoryFamily p) :
    PhysicalClauseIndex p → MarkedPath×MarkedPath :=
  fun c => (r (leftPhysicalChild p c),r (rightPhysicalChild p c))

theorem groupPhysicalChild_measurable (p : WholeHalf) : Measurable (groupPhysicalChild p) :=
  Measurable.of_eval (fun c=> (measurable_pi_apply (leftPhysicalChild p c)).prodMk
    (measurable_pi_apply (rightPhysicalChild p c)))

def rawOneClauseHistory (p : WholeHalf) (c : PhysicalClauseIndex p) : Measure (MarkedPath×MarkedPath) :=
  (halfFullKernel (indexedPhysicalHalf p (leftPhysicalChild p c))).prod
    (halfFullKernel (indexedPhysicalHalf p (rightPhysicalChild p c)))

instance (p : WholeHalf) (c : PhysicalClauseIndex p) : IsProbabilityMeasure (rawOneClauseHistory p c) := by
  unfold rawOneClauseHistory
  infer_instance

theorem groupPhysicalChild_raw (p : WholeHalf) :
    Measure.map (groupPhysicalChild p) (rawChildHistories p) = Measure.pi (rawOneClauseHistory p) := by
  let μ := fun c : PhysicalChildIndex p => halfFullKernel (indexedPhysicalHalf p c)
  let ν := μ ∘ splitPhysicalChild p
  let : ∀ i,SigmaFinite (ν i) := fun i => by
    change SigmaFinite (halfFullKernel (indexedPhysicalHalf p (splitPhysicalChild p i)))
    infer_instance
  let : ∀ i : PhysicalClauseIndex p,SigmaFinite (ν (Sum.inl i)) := fun i => by infer_instance
  let : ∀ i : PhysicalClauseIndex p,SigmaFinite (ν (Sum.inr i)) := fun i => by infer_instance
  have hCongr := (measurePreserving_piCongrLeft ν (splitPhysicalChild p).symm)
  have hS := measurePreserving_sumPiEquivProdPi ν
  have hP := (measurePreserving_arrowProdEquivProdArrow MarkedPath MarkedPath (PhysicalClauseIndex p)
    (fun c=>ν (Sum.inl c)) (fun c=>ν (Sum.inr c))).symm
  have hF :
      (fun c : PhysicalChildIndex p => ν ((splitPhysicalChild p).symm c))=μ := by
    funext c
    simp only [ν,Function.comp_apply,Equiv.apply_symm_apply]
  rw [hF] at hCongr
  exact (hP.comp (hS.comp hCongr)).map_eq

def groupedWarningBits (p : WholeHalf) (r : PhysicalClauseIndex p→MarkedPath×MarkedPath) :
    PhysicalClauseIndex p→Bool :=
  fun c => rootWarning (r c).1 && rootWarning (r c).2

def groupedLegal (p : WholeHalf) (r : PhysicalClauseIndex p→MarkedPath×MarkedPath) : Prop :=
  (∀ j : Fin (actualArm p true).1,groupedWarningBits p r ⟨true,j⟩=false) ∨
  (∀ j : Fin (actualArm p false).1,groupedWarningBits p r ⟨false,j⟩=false)

theorem groupedWarningBits_measurable (p : WholeHalf) : Measurable (groupedWarningBits p) := by
  apply Measurable.of_eval
  intro c
  let B : (PhysicalClauseIndex p→MarkedPath×MarkedPath)→Bool×Bool :=
    fun r=>(rootWarning (r c).1,rootWarning (r c).2)
  have hB : Measurable B :=
    (rootWarning_measurable.comp (measurable_fst.comp (measurable_pi_apply c))).prodMk
      (rootWarning_measurable.comp (measurable_snd.comp (measurable_pi_apply c)))
  exact (measurable_of_finite (fun q : Bool×Bool => q.1 && q.2)).comp hB

theorem groupedLegal_measurable (p : WholeHalf) :
    MeasurableSet {r | groupedLegal p r} := by
  change MeasurableSet (groupedWarningBits p ⁻¹' {b |
    (∀ j : Fin (actualArm p true).1,b ⟨true,j⟩=false) ∨
      (∀ j : Fin (actualArm p false).1,b ⟨false,j⟩=false)})
  exact (Set.to_countable _).measurableSet.preimage (groupedWarningBits_measurable p)

theorem groupPhysicalChild_legal_preimage (p : WholeHalf) :
    groupPhysicalChild p ⁻¹' {r | groupedLegal p r} = keptChildHistories p := by
  ext r
  rw [keptChildHistoriesBits]
  change groupedLegal p (groupPhysicalChild p r) ↔ _
  simp only [groupedLegal,groupedWarningBits,groupPhysicalChild,leftPhysicalChild,rightPhysicalChild,
    childBitArmSafe,allChildWarningBits]
  have h (a b : Bool) : (a && b)=false ↔ ¬(a=true ∧ b=true) := by cases a <;> cases b <;> simp
  simp only [h]

theorem groupedWarningBits_fibre (p : WholeHalf) (b : PhysicalClauseIndex p→Bool) :
    groupedWarningBits p ⁻¹' {b} = Set.univ.pi (fun c=>clauseBitEvent (b c)) := by
  ext r
  simp [groupedWarningBits,clauseBitEvent,funext_iff]

theorem true_grouped_children_given_clause_bits (p : WholeHalf) (b : PhysicalClauseIndex p→Bool)
    (hb : (∀ j : Fin (actualArm p true).1,b ⟨true,j⟩=false) ∨
      (∀ j : Fin (actualArm p false).1,b ⟨false,j⟩=false)) :
    ProbabilityTheory.cond
      (Measure.map (groupPhysicalChild p)
        (ProbabilityTheory.cond (rawChildHistories p) (keptChildHistories p)))
      (groupedWarningBits p ⁻¹' {b}) =
      Measure.pi (fun c => ProbabilityTheory.cond (rawOneClauseHistory p c) (clauseBitEvent (b c))) := by
  rw [← groupPhysicalChild_legal_preimage,← cond_map_to_report _ (groupPhysicalChild_measurable p)
    (groupedLegal_measurable p),groupPhysicalChild_raw,groupedWarningBits_fibre]
  apply cond_selected_pi_rect _ _ (fun c=>clauseBitEvent_measurable (b c)) _ (groupedLegal_measurable p)
  intro r hr
  have hB : groupedWarningBits p r=b := by
    rwa [← groupedWarningBits_fibre] at hr
  change (∀ j : Fin (actualArm p true).1,groupedWarningBits p r ⟨true,j⟩=false) ∨
    (∀ j : Fin (actualArm p false).1,groupedWarningBits p r ⟨false,j⟩=false)
  rwa [hB]

def decodeActualClauseReports (p : WholeHalf) (r : MarkedPath) :
    PhysicalClauseIndex p→MarkedPath×MarkedPath := groupPhysicalChild p (decodeActualChildren p r)

theorem decodeActualClauseReports_measurable (p : WholeHalf) :
    Measurable (decodeActualClauseReports p) :=
  (groupPhysicalChild_measurable p).comp (decodeActualChildren_measurable p)

theorem actualHalf_clause_reports_after_true_bits :
    ∀ᵐ p ∂wholeBareLaw,∀ b : PhysicalClauseIndex p→Bool,
    ((∀ j : Fin (actualArm p true).1,b ⟨true,j⟩=false) ∨
      (∀ j : Fin (actualArm p false).1,b ⟨false,j⟩=false)) →
    Measure.map (decodeActualClauseReports p)
      (ProbabilityTheory.cond (halfFullKernel p)
        ((groupedWarningBits p ∘ decodeActualClauseReports p) ⁻¹' {b})) =
      Measure.pi (fun c => ProbabilityTheory.cond (rawOneClauseHistory p c) (clauseBitEvent (b c))) := by
  filter_upwards [actualHalf_cond_selected,decodeActualChildren_assembled_ae] with p hp hA
  intro b hb
  let K := keptChildHistories p
  let μ := ProbabilityTheory.cond (rawChildHistories p) K
  let E := groupedWarningBits p ⁻¹' {b}
  have hE : MeasurableSet E := (measurableSet_singleton _).preimage (groupedWarningBits_measurable p)
  have hG : Measure.map (decodeActualClauseReports p) (halfFullKernel p) =
      Measure.map (groupPhysicalChild p) μ := by
    rw [hp,Measure.map_map (decodeActualClauseReports_measurable p) (assembledHalf_measurable p)]
    apply Measure.map_congr
    filter_upwards [(cond_absolutelyContinuous (μ:=rawChildHistories p) (s:=K)).ae_le hA] with r hr
    exact congrArg (groupPhysicalChild p) hr
  change Measure.map (decodeActualClauseReports p)
    (ProbabilityTheory.cond (halfFullKernel p) (decodeActualClauseReports p ⁻¹' E)) = _
  rw [← cond_map_to_report _ (decodeActualClauseReports_measurable p) hE,hG]
  exact true_grouped_children_given_clause_bits p b hb

#print axioms actualHalf_clause_reports_after_true_bits
#print axioms groupPhysicalChild_raw
#print axioms true_grouped_children_given_clause_bits
end Response.SATModel.EnergyBridge
