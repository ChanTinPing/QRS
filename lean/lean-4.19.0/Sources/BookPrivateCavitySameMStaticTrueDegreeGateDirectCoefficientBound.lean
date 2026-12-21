module

public import BookPrivateCavitySameMStaticTrueDegreeGateDirectCoefficient
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

theorem degree_gate_actual_direct_coefficient_bound
    (g : Graph) (T : Finset Offer) (hT : ∀ q∈T,Eligible g q)
    (e : Edge) (he : e∈g) (p : Option Offer) (τ : Offer) (a : ℝ≥0∞) [Fact (a≤1)]
    (d N : ℕ) (m n : ↥(degreeGateDirectRoster T d e p))
    (hDepthM : N+m.1.1.length+1≤d) (hDepthN : N+n.1.1.length+1≤d)
    (s h H : ℝ) (hs : s∈Set.Icc 0 1) (hh : 0<h) (hH : 0≤H)
    (hCal : ∀ j≥N,∀ (r : CutEdge g) (Z : Finset Offer), Z.card≤3→∀ t∈Set.Icc (0:ℝ) 1,
      (∏ q∈((degreeGateEdgeCatalog T).offers r.1)\Z,
        (1-(degreeGateEdgeCatalog T).gatedBranchLaw (degreeGateFixedTypeClock τ a) j r.1 q
          ((degreeGateEdgeCatalog T).gatedHit j r.1 q t)).toReal) ≤ H*degreeGateModelQ h t) :
    let U := degreeGateDirectRoster T d e p
    let A := (Finset.univ.filter fun q : ↥U=>q.1.2=τ).erase m |>.erase n
    let P := degreeGatePositiveSelected U m.1 n.1
    ∃ k, k≤m.1.1.length ∧ k≤n.1.1.length ∧
      P.card=(m.1.1.length-k)+(n.1.1.length-k)+k ∧
      |degreeGateMean (degreeGateDelta m (degreeGateDelta n (degreeGateDirectPay T d e p s)))
        A.toList ∅ a.toReal| ≤
        2*(H^(1+2*P.card)*degreeGateModelQ h s*
          degreeGateForkMass h (m.1.1.length-k) (n.1.1.length-k) k 1) := by
  intro U A P
  obtain ⟨k,hkm,hkn,hPC,hMass⟩ := degree_gate_actual_marked_fork_mass g T hT e he p τ a d N
    m.1 n.1 m.2 n.2 hDepthM hDepthN s h H hs hh hH hCal
  refine ⟨k,hkm,hkn,hPC,?_⟩
  rw [degree_gate_direct_marked_coefficient_eq]
  let ν := Measure.pi (fun q : ↥U=>degreeGateMarkedClock τ a m.1 n.1 q.1)
  let E (i j : Bool) := {x : ↥U→ℝ | degreeGateDirectSurvives T d e p
    (degreeGateTwoMarkClock (degreeGateDirectTapeExtend T d e p x) m.1 n.1 i j) s}
  have hE (i j : Bool) : MeasurableSet (E i j) :=
    degree_gate_measurable_direct_survives T d e p _ _ measurable_const (fun q=>
        degree_gate_toggle_clock_measurable _
          (degree_gate_measurable_direct_tape_extend T d e p) m.1 n.1 q i j)
  letI : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hB := degree_gate_mixed_truth_abs_mean ν E hE
  change |∫ x,degreeGateSecondBit (fun i j=>degreeGateTruth (x∈E i j)) ∂ν|≤_
  refine hB.trans ?_
  have hP := ENNReal.toReal_mono ENNReal.ofReal_ne_top hMass
  have hNon : 0≤ H^(1+2*P.card)*degreeGateModelQ h s*
      degreeGateForkMass h (m.1.1.length-k) (n.1.1.length-k) k 1 := by
    rw [degree_gate_shared_trunk_fork_mass h hh _ _ _ 1 (by norm_num),
      degree_gate_chain_mass_closed h hh _ 1 (by norm_num)]
    have hPrim : 0≤degreeGatePriorityPrimitive h 1 := by
      unfold degreeGatePriorityPrimitive
      apply div_nonneg _ (by positivity)
      exact Real.log_nonneg (by nlinarith)
    unfold degreeGateModelQ
    positivity
  rw [ENNReal.toReal_ofReal hNon] at hP
  exact mul_le_mul_of_nonneg_left hP (by norm_num)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
