module

public import BookPrivateCavitySameMStaticTrueDegreeGateClockMixture
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section

def degreeGateBitLaw (a : ℝ≥0∞) : Measure Bool :=
  a • Measure.dirac true + (1-a) • Measure.dirac false

instance degreeGateBitLaw_probability (a : ℝ≥0∞) [h : Fact (a≤1)] :
    IsProbabilityMeasure (degreeGateBitLaw a) := by
  constructor
  simp [degreeGateBitLaw,Measure.add_apply,Measure.smul_apply,tsub_add_cancel_of_le h.out,add_comm a]

def degreeGateCollapseBit (x : Bool×ℝ) : ℝ := if x.1 then 0 else x.2

theorem measurable_degree_gate_collapse : Measurable degreeGateCollapseBit := by
  have H : MeasurableSet ((Prod.fst : Bool×ℝ→Bool) ⁻¹' {true}) :=
    (measurableSet_singleton _).preimage measurable_fst
  exact measurable_const.piecewise H measurable_snd

theorem degree_gate_clock_collapse_exact (a : ℝ≥0∞) [Fact (a≤1)] :
    Measure.map degreeGateCollapseBit ((degreeGateBitLaw a).prod clockMeasure)=degreeGateZeroClock a := by
  classical
  ext S hS
  rw [Measure.map_apply measurable_degree_gate_collapse hS]
  let A := (if (0:ℝ)∈S then Set.univ else (∅ : Set ℝ))
  have hA : MeasurableSet A := by by_cases h : (0:ℝ)∈S <;> simp [A,h]
  have hSplit : degreeGateCollapseBit ⁻¹' S = ({true}×ˢ A)∪({false}×ˢ S) := by
    ext x
    rcases x with ⟨b,x⟩
    cases b <;> simp [degreeGateCollapseBit,A]
  have hDis : Disjoint ({true}×ˢ A) ({false}×ˢ S) := by
    apply Set.disjoint_left.mpr
    rintro ⟨b,x⟩ h1 h2
    have hb1 : b=true := h1.1
    have hb2 : b=false := h2.1
    simp [hb1] at hb2
  rw [hSplit,measure_union hDis ((measurableSet_singleton _).prod hS),
    Measure.prod_prod,Measure.prod_prod]
  by_cases h : (0:ℝ)∈S <;>
    simp [degreeGateBitLaw,degreeGateZeroClock,A,h,hA,Measure.add_apply,Measure.smul_apply,
      Measure.dirac_apply,indicator_of_mem,indicator_of_not_mem]

/-- Realize the independent mixed clocks as independent pairs of a
Bernoulli gate and an ordinary positive priority, coordinate by
coordinate. The physical gate experiment and probability recursion
therefore use the same finite product measure, not an exchangeability
assumption about the resulting collapsed tape. -/
theorem degree_gate_clock_product_collapse {ι : Type*} [Fintype ι]
    (a : ι→ℝ≥0∞) (h : ∀ i,a i≤1) :
    Measure.map (fun x : ι→Bool×ℝ => fun i=>degreeGateCollapseBit (x i))
      (Measure.pi (fun i=>(degreeGateBitLaw (a i)).prod clockMeasure)) =
        Measure.pi (fun i=>degreeGateZeroClock (a i)) := by
  classical
  letI : ∀ i,Fact (a i≤1) := fun i=>⟨h i⟩
  letI : ∀ i,IsProbabilityMeasure ((degreeGateBitLaw (a i)).prod clockMeasure) := fun i=>inferInstance
  letI : ∀ i,IsProbabilityMeasure (degreeGateZeroClock (a i)) := fun i=>inferInstance
  letI : ∀ i,SigmaFinite ((degreeGateBitLaw (a i)).prod clockMeasure) := fun i=>inferInstance
  letI : ∀ i,SigmaFinite (degreeGateZeroClock (a i)) := fun i=>inferInstance
  symm
  apply Measure.pi_eq
  intro S hS
  have hMeas : Measurable (fun x : ι→Bool×ℝ => fun i=>degreeGateCollapseBit (x i)) :=
    measurable_pi_lambda _ (fun i=>measurable_degree_gate_collapse.comp (measurable_pi_apply i))
  rw [Measure.map_apply hMeas (MeasurableSet.pi (Set.to_countable (Set.univ : Set ι)) (fun i _=>hS i))]
  have hE : (fun x : ι→Bool×ℝ => fun i=>degreeGateCollapseBit (x i)) ⁻¹' (univ.pi S) =
      univ.pi (fun i=>degreeGateCollapseBit ⁻¹' S i) := by ext x; simp
  rw [hE,Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [←degree_gate_clock_collapse_exact (a i),Measure.map_apply measurable_degree_gate_collapse (hS i)]
end
end JSP960.BookPrivateCavity
