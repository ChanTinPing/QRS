module

public import BookPrivateCavitySameMStaticTrueDegreeGateActualPathException
public import BookPrivateCavitySameMStaticTrueDegreeGatePositiveMass
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

def degreeGateMarkWeight (τ : Offer) (a : ℝ≥0∞) (m n q : DegreeGateWordOffer) : ℝ≥0∞ :=
  if q=m ∨ q=n then 0 else if q.2=τ then a else 0

def degreeGateMarkedClock (τ : Offer) (a : ℝ≥0∞) (m n q : DegreeGateWordOffer) : Measure ℝ :=
  degreeGateZeroClock (degreeGateMarkWeight τ a m n q)

theorem degree_gate_mark_weight_le (τ : Offer) (a : ℝ≥0∞) [h : Fact (a≤1)]
    (m n q : DegreeGateWordOffer) : degreeGateMarkWeight τ a m n q≤1 := by
  unfold degreeGateMarkWeight
  split_ifs <;> simp [h.out]

instance degree_gate_marked_clock_prob (τ : Offer) (a : ℝ≥0∞) [Fact (a≤1)]
    (m n q : DegreeGateWordOffer) : IsProbabilityMeasure (degreeGateMarkedClock τ a m n q) := by
  unfold degreeGateMarkedClock
  letI : Fact (degreeGateMarkWeight τ a m n q≤1) := ⟨degree_gate_mark_weight_le τ a m n q⟩
  infer_instance

theorem degree_gate_marked_clock_eq (τ : Offer) (a : ℝ≥0∞) (m n q : DegreeGateWordOffer)
    (hm : q≠m) (hn : q≠n) :
    degreeGateMarkedClock τ a m n q = degreeGateFixedTypeClock τ a q.2 := by
  simp [degreeGateMarkedClock,degreeGateMarkWeight,degreeGateFixedTypeClock,hm,hn]

theorem degree_gate_marked_clock_off_cone (U : Finset DegreeGateWordOffer) (e : Edge)
    (τ : Offer) (a : ℝ≥0∞) (m n : DegreeGateWordOffer) :
    ∀ o∈degreeGateMixedOff U e m n,∀ u,DegreeGateClockCone o u→
      degreeGateMarkedClock τ a m n u = degreeGateFixedTypeClock τ a u.2 := by
  intro o ho u hu
  obtain ⟨_,_,hm,hn⟩ := mem_filter.mp ho
  exact degree_gate_marked_clock_eq τ a m n u (fun h=>hm (h ▸ hu)) (fun h=>hn (h ▸ hu))

theorem degree_gate_zero_clock_restrict_positive (a : ℝ≥0∞) :
    (degreeGateZeroClock a).restrict (Set.Ioi 0)=(1-a) • clockMeasure := by
  have hsub : Set.Ioc (0:ℝ) 1 ⊆ Set.Ioi 0 := fun _ hx=>hx.1
  have hClock : clockMeasure.restrict (Set.Ioi 0)=clockMeasure := by
    unfold clockMeasure
    rw [Measure.restrict_restrict measurableSet_Ioi,inter_eq_right.mpr hsub]
  rw [degreeGateZeroClock,Measure.restrict_add,Measure.restrict_smul,
    Measure.restrict_smul,restrict_dirac]
  norm_num [hClock]

theorem degree_gate_positive_coordinate_remove_atoms {I : Type*} [Fintype I]
    (c : I→ℝ≥0∞) (hc : ∀ i,c i≤1)
    (A : Set (I→ℝ)) (hA : MeasurableSet A) (hPos : ∀ x∈A,∀ i,0<x i)
    (F : (I→ℝ)→ℝ≥0∞) :
    (∫⁻ x in A,F x ∂(Measure.pi fun i=>degreeGateZeroClock (c i))) ≤
      ∫⁻ x in A,F x ∂(Measure.pi fun _ : I=>clockMeasure) := by
  letI (i : I) : Fact (c i≤1) := ⟨hc i⟩
  letI (i : I) : IsProbabilityMeasure (degreeGateZeroClock (c i)) := inferInstance
  let R := Set.univ.pi (fun _ : I=>Set.Ioi (0:ℝ))
  have hAR : A⊆R := by simpa [R,Set.subset_def] using hPos
  let ν := Measure.pi fun i=>degreeGateZeroClock (c i)
  change (∫⁻ x,F x ∂ν.restrict A)≤_
  rw [←inter_eq_left.mpr hAR,←Measure.restrict_restrict hA]
  rw [inter_eq_left.mpr hAR]
  have hν : ν.restrict R = Measure.pi fun i=>(1-c i) • clockMeasure := by
    dsimp [ν,R]
    rw [Measure.restrict_pi_pi]
    simp_rw [degree_gate_zero_clock_restrict_positive]
  rw [hν,degree_gate_pi_scalar _ (fun _=>tsub_le_self),Measure.restrict_smul,lintegral_smul_measure]
  exact mul_le_of_le_one_left' (Finset.prod_le_one' (fun _ _=>tsub_le_self))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
