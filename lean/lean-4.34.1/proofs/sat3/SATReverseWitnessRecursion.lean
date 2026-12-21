module

public import SATReverseForwardWitness
public import SATReverseActualSocketKLLimit
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn Filter Set
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {Γ : SignedReports d}

def miss (b : Bool) (v : ℝ≥0∞) : ℝ≥0∞ := if b then 0 else v
theorem miss_le (b : Bool) (v : ℝ≥0∞) : miss b v ≤ v := by
  cases b <;> simp [miss]

theorem miss_meas {A : Type*} [MeasurableSpace A] {b : A → Bool} {f : A → ℝ≥0∞}
    (hb : Measurable b) (hf : Measurable f) :
    Measurable (fun x=>miss (b x) (f x)) :=
  Measurable.ite ((measurableSet_singleton true).preimage hb) measurable_const hf

theorem shift_miss {A I : Type*} [MeasurableSpace A] [MeasurableSpace I]
    [MeasurableSingletonClass I] (μ : Measure A) {L : A→I×Bool} (hL : Measurable L)
    (D : I → ℝ≥0∞) (f : A → ℝ≥0∞) (i : I × Bool) :
    let ν := ProbabilityTheory.cond μ (L ⁻¹' {i})
    miss i.2 (D i.1) ≤ (∫⁻ z,miss (L z).2 (f z) ∂ν) +
      miss i.2 (D i.1 - ∫⁻ z,f z ∂ν) := by
  intro ν
  have he : ∀ᵐ z ∂ν,L z=i := ae_cond_mem ((measurableSet_singleton i).preimage hL)
  have hh : (∫⁻ z,miss (L z).2 (f z) ∂ν) = ∫⁻ z,miss i.2 (f z) ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [he] with z hz
    rw [hz]
  rw [hh]
  cases hi : i.2
  · simp only [miss,Bool.false_eq_true,ite_false]
    exact tsub_le_iff_left.mp le_rfl
  · simp [miss]

theorem hitPayment_unit (K : HalfReader d) (r t : ClauseHalfSnapshot d) :
    hitPayment K r t ≤ 1 := by
  unfold hitPayment
  split
  · exact ENNReal.ofReal_le_one.mpr (gap_range _).2
  · exact bot_le

theorem clausePay_two (K : HalfReader d) (z : ClauseRecord) : clausePay K z ≤ 2 := by
  unfold clausePay
  dsimp only
  exact (add_le_add (hitPayment_unit K _ _) (hitPayment_unit K _ _)).trans_eq (by norm_num)

def forwardV (K : HalfReader d) (x : VariableLabel d) :=
  miss x.2 (ENNReal.ofReal (variableGap K x.1))
def forwardC (K : HalfReader d) (x : ClauseLabel d) :=
  miss x.2 (ENNReal.ofReal (clauseGap K x.1))

def scaledV (W : ℝ → ℝ) (K : HalfReader d) :=
  ∫⁻ x,ENNReal.ofReal (W (variableFieldLive x)) * forwardV K (literalVariableLabel d x)
    ∂variableCavityRecordLaw
def scaledC (W : ℝ → ℝ) (K : HalfReader d) :=
  ∫⁻ x,ENNReal.ofReal (W (clauseFieldLive x)) * forwardC K (literalClauseLabel d x)
    ∂clauseCavityRecordLaw

def paidV (W : ℝ → ℝ) (K : HalfReader d) :=
  ∫⁻ x,ENNReal.ofReal (W (variableFieldLive x)) * miss (vSignal x) (variablePay K x)
    ∂variableCavityRecordLaw
def paidC (W : ℝ → ℝ) (K : HalfReader d) :=
  ∫⁻ x,ENNReal.ofReal (W (clauseFieldLive x)) * miss (cSignal x) (clausePay K x)
    ∂clauseCavityRecordLaw

theorem shiftV {W : ℝ → ℝ} (hw : Measurable W)
    (hi : Integrable (fun x=>W (variableFieldLive x)) variableCavityRecordLaw)
    {ε : ℝ} (hε : 0<ε) :
    ∃ δ : ℝ≥0∞,0<δ ∧ ∀ᶠ n in atTop,∀ K : HalfReader n,
      stepError K false ≤ δ → scaledV W K ≤ paidV W K + ENNReal.ofReal ε := by
  obtain ⟨δ,hδ,h⟩ := witness_shift variableCavityRecordLaw
    literalVariableLabel (fun n a=>(finiteShapeField n a.1).val)
    literalVariableLabel_measurable (show Measurable variableFieldLive from
      measurable_subtypeVal.comp (interiorized_measurable variableFieldVal_measurable))
    (fun z=>⟨(interiorized variableFieldVal z).property.1,(interiorized variableFieldVal z).property.2.le⟩)
    (fun n a=>(finiteShapeField n a.1).property) variableFieldLive_L1 hw hi hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h] with n hn K he
  refine hn (forwardV K) (vExcess K) _ (miss_meas vSignal_meas (variablePay_meas K)) ?_ ?_ he ?_
  · intro i
    exact (miss_le _ _).trans ((ENNReal.ofReal_le_one.mpr (gap_range _).2).trans (by norm_num))
  · intro z
    exact (miss_le _ _).trans ((min_le_left _ _).trans (by norm_num))
  · exact shift_miss _ (literalVariableLabel_measurable n)
      (fun x=>ENNReal.ofReal (variableGap K x)) (variablePay K)

theorem shiftC {W : ℝ → ℝ} (hw : Measurable W)
    (hi : Integrable (fun x=>W (clauseFieldLive x)) clauseCavityRecordLaw)
    {ε : ℝ} (hε : 0<ε) :
    ∃ δ : ℝ≥0∞,0<δ ∧ ∀ᶠ n in atTop,∀ K : HalfReader n,
      stepError K true ≤ δ → scaledC W K ≤ paidC W K + ENNReal.ofReal ε := by
  obtain ⟨δ,hδ,h⟩ := witness_shift clauseCavityRecordLaw
    literalClauseLabel clauseShapeEstimator literalClauseLabel_measurable
    (show Measurable clauseFieldLive from
      measurable_subtypeVal.comp (interiorized_measurable clauseFieldVal_measurable))
    (fun z=>⟨(interiorized clauseFieldVal z).property.1,(interiorized clauseFieldVal z).property.2.le⟩)
    clauseShapeEstimator_range clauseFieldLive_L1 hw hi hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h] with n hn K he
  refine hn (forwardC K) (cExcess K) _ (miss_meas cSignal_meas (clausePay_measurable K)) ?_ ?_ he ?_
  · intro i
    exact (miss_le _ _).trans ((ENNReal.ofReal_le_one.mpr (gap_range _).2).trans (by norm_num))
  · intro z
    exact (miss_le _ _).trans (clausePay_two K z)
  · exact shift_miss _ (literalClauseLabel_measurable n)
      (fun x=>ENNReal.ofReal (clauseGap K x)) (clausePay K)

#print axioms shiftV
#print axioms shiftC
end Response.SATModel.ReverseReport
