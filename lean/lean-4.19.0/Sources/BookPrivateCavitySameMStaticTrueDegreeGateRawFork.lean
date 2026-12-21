module

public import BookPrivateCavitySameMStaticTrueDegreeGateMarkRosterUsed
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.PriorityClockLaw MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

theorem degree_gate_raw_two_spine_volume (T : Finset Offer) (d : ℕ) (e : Edge)
    (p : Option Offer) (m n : DegreeGateWordOffer)
    (hm : m∈degreeGateDirectRoster T d e p) (hn : n∈degreeGateDirectRoster T d e p)
    (s : ℝ) :
    let U := degreeGateDirectRoster T d e p
    let P := degreeGatePositiveSelected U m n
    let A := {x : ↥P→ℝ |
      let C := degreeGateRestrictedTapeExtend (Subtype.val : ↥P→DegreeGateWordOffer) x
      DegreeGatePositiveSpine C s m.1 ∧ DegreeGatePositiveSpine C s n.1}
    ∃ k, k≤m.1.length ∧ k≤n.1.length ∧
      P.card=(m.1.length-k)+(n.1.length-k)+k ∧
      (Measure.pi fun _ : ↥P=>clockMeasure) A ≤
        (((m.1.length-k)+(n.1.length-k)).choose (m.1.length-k):ℝ≥0∞)*
        (P.card.factorial:ℝ≥0∞)⁻¹ := by
  intro U P A
  obtain ⟨k,hkm,hkn,E,hE⟩ := degree_gate_actual_fork_slot_equiv T d e p m n hm hn
  let l := m.1.length-k
  let r := n.1.length-k
  let I := DegreeGateForkSlots k l r
  have hCardP : P.card=l+r+k := by
    rw [←Fintype.card_coe,←Fintype.card_congr E,degree_gate_fork_slots_card]
  refine ⟨k,hkm,hkn,hCardP,?_⟩
  let F := MeasurableEquiv.piCongrLeft (fun _ : ↥P=>ℝ) E
  have hF := MeasureTheory.measurePreserving_piCongrLeft (fun _ : ↥P=>clockMeasure) E
  let C (x : ↥P→ℝ) := degreeGateRestrictedTapeExtend (Subtype.val : ↥P→DegreeGateWordOffer) x
  have hC (q : DegreeGateWordOffer) : Measurable (fun x=>C x q) :=
    degree_gate_restricted_tape_measurable (Subtype.val : ↥P→DegreeGateWordOffer) q
  have hA : MeasurableSet A :=
    (degree_gate_positive_spine_measurable C (fun _=>s) m.1 hC measurable_const).inter
      (degree_gate_positive_spine_measurable C (fun _=>s) n.1 hC measurable_const)
  let B : Set (I→ℝ) := F ⁻¹' A
  have hApply (x : I→ℝ) (i : I) : F x (E i)=x i :=
    MeasurableEquiv.piCongrLeft_apply_apply E (β:=fun _ : ↥P=>ℝ) x i
  have hDom (x : I→ℝ) (hx : x∈B) (hX : Function.Injective x) :
      x∈rankingEvent (degreeGateForkSchedules k l r) := by
    apply degree_gate_fork_schedule_cover
    · have hX' : Function.Injective (F x) := by
        intro a b hEq
        obtain ⟨i,rfl⟩ := E.surjective a
        obtain ⟨j,rfl⟩ := E.surjective b
        rw [hApply,hApply] at hEq
        exact congrArg E (hX hEq)
      have hE' := hE (F x) s hx.1 hx.2 hX'
      have he : F x∘E=x := by funext i; exact hApply x i
      rwa [he] at hE'
    · exact hX
  rw [←hF.measure_preimage hA.nullMeasurableSet]
  change (Measure.pi fun _ : I=>clockMeasure) B ≤ _
  have hMass : (Measure.pi fun _ : I=>clockMeasure) B ≤
      (Measure.pi fun _ : I=>clockMeasure) (rankingEvent (degreeGateForkSchedules k l r)) := by
    exact measure_mono_ae ((ae_injective (I:=I) clockMeasure).mono (fun x hx h=>hDom x h hx))
  refine hMass.trans ?_
  change (PriorityClockLaw.clockMeasure (I:=I) BookPrivateCavity.clockMeasure)
    (rankingEvent (degreeGateForkSchedules k l r)) ≤ _
  rw [measure_rankingEvent BookPrivateCavity.clockMeasure,hCardP]
  have hc : ((degreeGateForkSchedules k l r).card:ℝ≥0∞)≤((l+r).choose l:ℝ≥0∞) := by
    exact_mod_cast degree_gate_fork_schedule_card k l r
  exact mul_le_mul_right' hc _

theorem degree_gate_actual_marked_raw_fork_mass
    (g : Graph) (T : Finset Offer) (hT : ∀ q∈T,Eligible g q)
    (e : Edge) (he : e∈g) (p : Option Offer) (τ : Offer) (a : ℝ≥0∞) [Fact (a≤1)]
    (d : ℕ) (m n : DegreeGateWordOffer)
    (hm : m∈degreeGateDirectRoster T d e p) (hn : n∈degreeGateDirectRoster T d e p)
    (s : ℝ) (hs : s∈Set.Icc 0 1) :
    let U := degreeGateDirectRoster T d e p
    let P := degreeGatePositiveSelected U m n
    (Measure.pi fun q : ↥U=>degreeGateMarkedClock τ a m n q.1)
      {x | degreeGateSecondBit (fun i j=>degreeGateTruth
        (degreeGateDirectSurvives T d e p
          (degreeGateTwoMarkClock (degreeGateDirectTapeExtend T d e p x) m n i j) s))≠0} ≤
      (2:ℝ≥0∞)^P.card * (P.card.factorial:ℝ≥0∞)⁻¹ := by
  intro U P
  have hDm := (degree_gate_direct_roster_spec T d e p m.1 m.2).mp hm |>.2.1
  have hDn := (degree_gate_direct_roster_spec T d e p n.1 n.2).mp hn |>.2.1
  have hQ (t : ℝ) : degreeGateModelQ 0 t=1 := by simp [degreeGateModelQ]
  have hCal : ∀ j≥0,∀ (r : CutEdge g) (Z : Finset Offer), Z.card≤3→∀ t∈Set.Icc (0:ℝ) 1,
      (∏ q∈((degreeGateEdgeCatalog T).offers r.1)\Z,
        (1-(degreeGateEdgeCatalog T).gatedBranchLaw (degreeGateFixedTypeClock τ a) j r.1 q
          ((degreeGateEdgeCatalog T).gatedHit j r.1 q t)).toReal) ≤ 1*degreeGateModelQ 0 t := by
    intro j _ r Z _ t _
    simp only [hQ,mul_one]
    apply Finset.prod_le_one (fun _ _=>ENNReal.toReal_nonneg)
    intro q _
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (tsub_le_self : 1 -
      (degreeGateEdgeCatalog T).gatedBranchLaw (degreeGateFixedTypeClock τ a) j r.1 q
        ((degreeGateEdgeCatalog T).gatedHit j r.1 q t) ≤ 1)
  have hA := degree_gate_marked_witness_calibrated g T hT e he p τ a d 0 m n hm hn
    (by omega) (by omega) s 0 1 hs hCal
  have hB := degree_gate_project_marked_integral T d e p m n hm hn τ a s 0 1
  have hC := hA.trans hB
  dsimp only at hC
  simp only [hQ,one_pow,Finset.prod_const_one,mul_one,ENNReal.ofReal_one,lintegral_const,
    Measure.restrict_apply_univ,one_mul] at hC
  obtain ⟨k,hkm,hkn,hPC,hV⟩ := degree_gate_raw_two_spine_volume T d e p m n hm hn s
  refine hC.trans (hV.trans ?_)
  apply mul_le_mul_right'
  have hChoose : ((m.1.length-k)+(n.1.length-k)).choose (m.1.length-k)≤
      2^((m.1.length-k)+(n.1.length-k)) := by
    by_cases h : (m.1.length-k)+(n.1.length-k)=0
    · have h0 : m.1.length-k=0 := by omega
      have h1 : n.1.length-k=0 := by omega
      simp [h0,h1]
    · exact (Nat.choose_le_two_pow _ _ (Nat.pos_of_ne_zero h)).le
  change P.card=(m.1.length-k)+(n.1.length-k)+k at hPC
  have hE : (m.1.length-k)+(n.1.length-k)≤P.card := by omega
  exact_mod_cast hChoose.trans (Nat.pow_le_pow_right (by norm_num) hE)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
