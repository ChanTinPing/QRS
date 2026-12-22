module

public import BookPrivateCavitySameMStaticTrueDegreeGateMarkedForkMass
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess MeasureTheory Set Real
open scoped Classical BigOperators ENNReal
noncomputable section

theorem degree_gate_truth_bounds (P : Prop) : 0≤degreeGateTruth P ∧ degreeGateTruth P≤1 := by
  by_cases h : P <;> simp [degreeGateTruth,h]

theorem degree_gate_truth_mixed_abs_le (F : Bool→Bool→Prop) :
    |degreeGateSecondBit (fun a b=>degreeGateTruth (F a b))|≤2 := by
  unfold degreeGateSecondBit
  apply abs_le.mpr
  obtain ⟨h₀,h₁⟩ := degree_gate_truth_bounds (F false false)
  obtain ⟨h₂,h₃⟩ := degree_gate_truth_bounds (F true false)
  obtain ⟨h₄,h₅⟩ := degree_gate_truth_bounds (F false true)
  obtain ⟨h₆,h₇⟩ := degree_gate_truth_bounds (F true true)
  constructor <;> linarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇]

theorem degree_gate_toggle_clock_measurable {X : Type*} [MeasurableSpace X]
    (C : X→DegreeGateWordOffer→ℝ) (hC : ∀ q,Measurable (fun x=>C x q))
    (m n q : DegreeGateWordOffer) (i j : Bool) :
    Measurable (fun x=>degreeGateTwoMarkClock (C x) m n i j q) := by
  by_cases h : q=m ∧ i=true ∨ q=n ∧ j=true
  · simp only [degreeGateTwoMarkClock,h,ite_true]
    exact
      (measurable_const : Measurable (fun _ : X=>(0:ℝ)))
  · simpa [degreeGateTwoMarkClock,h] using hC q

theorem degree_gate_mixed_truth_abs_mean {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (F : Bool→Bool→Set X)
    (hF : ∀ a b,MeasurableSet (F a b)) :
    let g (x : X) := degreeGateSecondBit (fun a b=>degreeGateTruth (x∈F a b))
    |∫ x,g x ∂ν| ≤ 2*(ν {x | g x≠0}).toReal := by
  intro g
  have hEach (a b : Bool) : Integrable (fun x=>degreeGateTruth (x∈F a b)) ν := by
    change Integrable ((F a b).indicator (fun _=>(1:ℝ))) ν
    exact (integrable_const 1).indicator (hF a b)
  have hg : Integrable g ν :=
    (((hEach true true).sub (hEach true false)).sub (hEach false true)).add (hEach false false)
  let B := {x | g x≠0}
  have hB : MeasurableSet B := by
    have hm (a b : Bool) : Measurable (fun x=>degreeGateTruth (x∈F a b)) :=
      measurable_const.indicator (hF a b)
    have hG : Measurable g :=
      (((hm true true).sub (hm true false)).sub (hm false true)).add (hm false false)
    exact (measurableSet_eq_fun hG measurable_const).compl
  calc
    _ ≤ ∫ x,|g x| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ x,B.indicator (fun _=>(2:ℝ)) x ∂ν := by
      apply integral_mono hg.abs ((integrable_const 2).indicator hB)
      intro x
      by_cases hx : x∈B
      · rw [Set.indicator_of_mem hx]
        exact degree_gate_truth_mixed_abs_le (fun a b=>x∈F a b)
      · rw [Set.indicator_of_notMem hx]
        have hz : g x=0 := not_not.mp hx
        simp [hz]
    _ = _ := by rw [integral_indicator_const _ hB]; simp [mul_comm,Measure.real,B]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
