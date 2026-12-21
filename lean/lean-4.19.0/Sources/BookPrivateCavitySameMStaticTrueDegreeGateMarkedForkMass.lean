module

public import BookPrivateCavitySameMStaticTrueDegreeGateForkWitnessMass
public import BookPrivateCavitySameMStaticTrueDegreeGateMarkedCalibrated
public import BookPrivateCavitySameMStaticTrueDegreeGateProjectMarked
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

theorem degree_gate_visit_card_eq (T : Finset Offer) (d : ℕ) (e : Edge)
    (p : Option Offer) (m n : DegreeGateWordOffer) :
    let U := degreeGateDirectRoster T d e p
    let P := degreeGatePositiveSelected U m n
    (degreeGateVisitWords U e m n).card=1+2*P.card := by
  intro U P
  have h := degree_gate_visit_clock_weight (R:=ℕ) T d e p m n (fun _=>0) 0 (fun _=>2)
  simp only [Finset.prod_const,pow_two] at h
  have hEq : 2^((degreeGateVisitWords U e m n).card)=2^(1+2*P.card) := by
    calc
      _ = 2*(2*2)^P.card := h
      _ = _ := by
        rw [pow_add,pow_one,show (2:ℕ)*2=2^2 by norm_num,←pow_mul]
  exact Nat.pow_right_injective (by norm_num : 1<(2:ℕ)) hEq

theorem degree_gate_actual_marked_fork_mass
    (g : Graph) (T : Finset Offer) (hT : ∀ q∈T,Eligible g q)
    (e : Edge) (he : e∈g) (p : Option Offer) (τ : Offer) (a : ℝ≥0∞) [Fact (a≤1)]
    (d N : ℕ) (m n : DegreeGateWordOffer)
    (hm : m∈degreeGateDirectRoster T d e p) (hn : n∈degreeGateDirectRoster T d e p)
    (hDepthM : N+m.1.length+1≤d) (hDepthN : N+n.1.length+1≤d)
    (s h H : ℝ) (hs : s∈Set.Icc 0 1) (hh : 0<h) (hH : 0≤H)
    (hCal : ∀ j≥N,∀ (r : CutEdge g) (Z : Finset Offer), Z.card≤3→∀ t∈Set.Icc (0:ℝ) 1,
      (∏ q∈((degreeGateEdgeCatalog T).offers r.1)\Z,
        (1-(degreeGateEdgeCatalog T).gatedBranchLaw (degreeGateFixedTypeClock τ a) j r.1 q
          ((degreeGateEdgeCatalog T).gatedHit j r.1 q t)).toReal) ≤ H*degreeGateModelQ h t) :
    let G := degreeGateDirectRoster T d e p
    let P := degreeGatePositiveSelected G m n
    ∃ k, k≤m.1.length ∧ k≤n.1.length ∧ P.card=(m.1.length-k)+(n.1.length-k)+k ∧
      (Measure.pi fun q : ↥G=>degreeGateMarkedClock τ a m n q.1)
        {x | degreeGateSecondBit (fun i j=>degreeGateTruth
          (degreeGateDirectSurvives T d e p
            (degreeGateTwoMarkClock (degreeGateDirectTapeExtend T d e p x) m n i j) s))≠0} ≤
      ENNReal.ofReal (H^(1+2*P.card)*degreeGateModelQ h s*
        degreeGateForkMass h (m.1.length-k) (n.1.length-k) k 1) := by
  intro G P
  have hA := degree_gate_marked_witness_calibrated g T hT e he p τ a d N m n hm hn
    hDepthM hDepthN s h H hs hCal
  have hB := degree_gate_project_marked_integral T d e p m n hm hn τ a s h H
  obtain ⟨k,hkm,hkn,hP,hC⟩ := degree_gate_actual_fork_integral T d e p m n hm hn s h H hh hH
  have hV := degree_gate_visit_card_eq T d e p m n
  dsimp only at hV
  have hD := hA.trans (hB.trans hC)
  rw [hV] at hD
  exact ⟨k,hkm,hkn,hP,hD⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
