module

public import BookPrivateCavitySameMStaticTrueDegreeGateAncestryAtlas
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

theorem degree_gate_raw_direct_coefficient
    (g : Graph) (T : Finset Offer) (hT : ∀ q∈T,Eligible g q)
    (e : Edge) (he : e∈g) (p : Option Offer) (τ : Offer) (a : ℝ≥0∞) [Fact (a≤1)]
    (d : ℕ) (m n : ↥(degreeGateDirectRoster T d e p))
    (s : ℝ) (hs : s∈Set.Icc 0 1) :
    let U := degreeGateDirectRoster T d e p
    let A := (Finset.univ.filter fun q : ↥U=>q.1.2=τ).erase m |>.erase n
    let P := degreeGatePositiveSelected U m.1 n.1;
      |degreeGateMean (degreeGateDelta m (degreeGateDelta n (degreeGateDirectPay T d e p s)))
        A.toList ∅ a.toReal| ≤ 2*(2^(P.card:ℕ)/(P.card.factorial:ℝ)) := by
  intro U A P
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
  have hMass := degree_gate_actual_marked_raw_fork_mass g T hT e he p τ a d m.1 n.1 m.2 n.2 s hs
  change |∫ x,degreeGateSecondBit (fun i j=>degreeGateTruth (x∈E i j)) ∂ν|≤_
  refine hB.trans ?_
  have hfin : (2:ℝ≥0∞)^P.card * (P.card.factorial:ℝ≥0∞)⁻¹≠⊤ := ENNReal.mul_ne_top
    (ENNReal.pow_ne_top (by norm_num)) (ENNReal.inv_ne_top.mpr (by exact_mod_cast (Nat.factorial_ne_zero _)))
  have hM := ENNReal.toReal_mono hfin hMass
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat,←div_eq_mul_inv] at hM
  exact mul_le_mul_of_nonneg_left hM (by norm_num)

theorem degree_gate_ancestor_count_window (T : Finset Offer) (d : ℕ) (e : Edge)
    (p : Option Offer) (m n : ↥(degreeGateDirectRoster T d e p)) :
    let P := degreeGatePositiveSelected (degreeGateDirectRoster T d e p) m.1 n.1
    max m.1.1.length n.1.1.length≤P.card ∧ P.card≤2*d := by
  intro P
  obtain ⟨k,hkm,hkn,hP,_⟩ := degree_gate_raw_two_spine_volume T d e p m.1 n.1 m.2 n.2 1
  change P.card=(m.1.1.length-k)+(n.1.1.length-k)+k at hP
  have hdm := (degree_gate_direct_roster_spec T d e p m.1.1 m.1.2).mp m.2 |>.2.1
  have hdn := (degree_gate_direct_roster_spec T d e p n.1.1 n.1.2).mp n.2 |>.2.1
  constructor <;> omega

theorem degree_gate_raw_deep_coefficient
    (g : Graph) (T : Finset Offer) (hT : ∀ q∈T,Eligible g q)
    (e : Edge) (he : e∈g) (p : Option Offer) (τ : Offer) (a : ℝ≥0∞) [Fact (a≤1)]
    (d L : ℕ) (m n : ↥(degreeGateDirectRoster T d e p))
    (s : ℝ) (hs : s∈Set.Icc 0 1)
    (hDeep : L≤max m.1.1.length n.1.1.length) :
    let U := degreeGateDirectRoster T d e p
    let A := (Finset.univ.filter fun q : ↥U=>q.1.2=τ).erase m |>.erase n
    |degreeGateMean (degreeGateDelta m (degreeGateDelta n (degreeGateDirectPay T d e p s)))
        A.toList ∅ a.toReal| ≤ 2*(2^(2*d:ℕ)/(L.factorial:ℝ)) := by
  intro U A
  have h := degree_gate_raw_direct_coefficient g T hT e he p τ a d m n s hs
  let P := degreeGatePositiveSelected U m.1 n.1
  have hB := degree_gate_ancestor_count_window T d e p m n
  change max m.1.1.length n.1.1.length≤P.card ∧ P.card≤2*d at hB
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply div_le_div₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hB.2) (by positivity)
  exact_mod_cast Nat.factorial_le (hDeep.trans hB.1)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
