module

public import BookPrivateCavitySameMStaticTrueDegreeGateBitMass
public import BookPrivateCavitySameMStaticTrueDegreeGateFixedGateMass
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical ENNReal BigOperators
noncomputable section

theorem degree_gate_actual_private_mix_average (u v : ℕ) (s0 : Offer) (T : Finset Offer) (d : ℕ)
    (τ : Offer) (a : ℝ≥0∞) [ha : Fact (a≤1)] :
    let G := degreeGateLayers T (degreeGateCoverStart u v s0) d
    let K := degreeGateEdgeCatalog T
    let e := canonicalEdge u v
    ((K.gatedTapeLaw (degreeGateFixedTypeClock τ a) d e none) {x | K.gatedSurvives d e none 1 x}).toReal =
      ∑ b : {t // t∈G.roster}→Bool,
        (degreeGateHostBitLaw G τ a {b}).toReal*
        degreeGateRankMass G.roster (degreeGateFiltered G.graph (degreeGateSelection G b)).toFinset
          (0,1) (fun _=>true) := by
  intro G K e
  let I := {t // t∈G.roster}
  let B := degreeGateHostBitLaw G τ a
  let R := degreeGateHostRankLaw G
  let X := degreeGateActualClockSurvival u v s0 T d
  letI : IsProbabilityMeasure R := by unfold R degreeGateHostRankLaw; infer_instance
  have hX := degree_gate_actual_clock_event_measurable u v s0 T d
  have hPre : MeasurableSet (degreeGateJointCollapsed G ⁻¹' X) :=
    hX.preimage (degree_gate_collapse_joint_measurable G)
  rw [←degree_gate_actual_clock_survival_mass u v s0 T d (degreeGateFixedTypeClock τ a),
    ←degree_gate_joint_collapse_measure G τ a ha.out,
    Measure.map_apply (degree_gate_collapse_joint_measurable G) hX]
  change ((B.prod R) (degreeGateJointCollapsed G ⁻¹' X)).toReal=_
  rw [Measure.prod_apply hPre,lintegral_fintype,ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro b _
    rw [ENNReal.toReal_mul,mul_comm]
    change (B {b}).toReal*(R (Prod.mk b ⁻¹' (degreeGateJointCollapsed G ⁻¹' X))).toReal=_
    by_cases h : degreeGateSelection G b⊆degreeGateSameType G τ
    · congr 1
      have hE : (Prod.mk b ⁻¹' (degreeGateJointCollapsed G ⁻¹' X)) =
          (fun z : I→ℝ=>fun t=>if t.1∈degreeGateSelection G b then 0 else z t) ⁻¹' X := by
        ext z
        have hVal : degreeGateJointCollapsed G (b,z) =
            (fun t : I=>if t.1∈degreeGateSelection G b then 0 else z t) := by
          funext t
          cases hb : b t <;> simp [degreeGateJointCollapsed,degree_gate_selection_test,hb]
        simp only [Set.mem_preimage,hVal]
      rw [hE]
      exact degree_gate_fixed_gate_clock_mass u v s0 T d τ (degreeGateSelection G b) h
    · have hb : B {b}=0 := degree_gate_invalid_pattern_null G τ a ha.out b h
      rw [hb,ENNReal.toReal_zero,zero_mul,zero_mul]
  · intro b _
    let w (t : I) := if G.physical t.1=τ then a else 0
    letI : ∀ i,Fact (w i≤1) := fun i=>⟨by simp [w]; split_ifs <;> simp [ha.out]⟩
    letI : ∀ i,IsProbabilityMeasure (degreeGateBitLaw (w i)) := fun _=>inferInstance
    have hB : IsProbabilityMeasure B := by unfold B degreeGateHostBitLaw; infer_instance
    exact ENNReal.mul_ne_top (measure_lt_top R _).ne (measure_lt_top B _).ne
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
