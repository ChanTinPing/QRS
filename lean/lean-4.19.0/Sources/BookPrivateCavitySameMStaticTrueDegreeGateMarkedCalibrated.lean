module

public import BookPrivateCavitySameMStaticTrueDegreeGateMixedCalibratedWitness
public import BookPrivateCavitySameMStaticTrueDegreeGateSpineExceptionalMass
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

theorem degree_gate_marked_witness_calibrated
    (g : Graph) (T : Finset Offer) (hT : ∀ q∈T,Eligible g q)
    (e : Edge) (he : e∈g) (p : Option Offer) (τ : Offer) (a : ℝ≥0∞) [Fact (a≤1)]
    (d N : ℕ) (m n : DegreeGateWordOffer)
    (hm : m∈degreeGateDirectRoster T d e p) (hn : n∈degreeGateDirectRoster T d e p)
    (hDepthM : N+m.1.length+1≤d) (hDepthN : N+n.1.length+1≤d)
    (s h H : ℝ) (hs : s∈Set.Icc 0 1)
    (hCal : ∀ j≥N,∀ (r : CutEdge g) (Z : Finset Offer), Z.card≤3→∀ t∈Set.Icc (0:ℝ) 1,
      (∏ q∈((degreeGateEdgeCatalog T).offers r.1)\Z,
        (1-(degreeGateEdgeCatalog T).gatedBranchLaw (degreeGateFixedTypeClock τ a) j r.1 q
          ((degreeGateEdgeCatalog T).gatedHit j r.1 q t)).toReal) ≤ H*degreeGateModelQ h t) :
    let G := degreeGateDirectRoster T d e p
    let P := degreeGateMixedSelected G m n
    let Ppos := degreeGatePositiveSelected G m n
    let V := degreeGateVisitWords G e m n
    let L (x : ↥P→ℝ) := degreeGateRestrictedTapeExtend (Subtype.val : ↥P→DegreeGateWordOffer) x
    let A := {x | DegreeGatePositiveSpine (L x) s m.1 ∧ DegreeGatePositiveSpine (L x) s n.1}
    (Measure.pi fun q : ↥G=>degreeGateMarkedClock τ a m n q.1)
       {x | degreeGateSecondBit (fun i j=>degreeGateTruth
         (degreeGateDirectSurvives T d e p
           (degreeGateTwoMarkClock (degreeGateDirectTapeExtend T d e p x) m n i j) s))≠0} ≤
      ∫⁻ y in A, ENNReal.ofReal (H^V.card *
        (degreeGateModelQ h s * ∏ q∈Ppos,(degreeGateModelQ h (L y q))^2))
        ∂(Measure.pi fun z : ↥P=>degreeGateMarkedClock τ a m n z.1) := by
  intro G P Ppos V L A
  refine (degree_gate_mixed_path_witness_exception_bound T d e p τ a m n hm hn s).trans ?_
  have hL (u : DegreeGateWordOffer) : Measurable (fun x=>L x u) :=
    degree_gate_restricted_tape_measurable (Subtype.val : ↥P→DegreeGateWordOffer) u
  have hA : MeasurableSet A :=
    (degree_gate_positive_spine_measurable L (fun _=>s) m.1 hL measurable_const).inter
      (degree_gate_positive_spine_measurable L (fun _=>s) n.1 hL measurable_const)
  apply setLIntegral_mono' hA
  intro x hx
  change DegreeGatePositiveSpine (L x) s m.1 ∧ DegreeGatePositiveSpine (L x) s n.1 at hx
  let K := degreeGateEdgeCatalog T
  let μ := degreeGateFixedTypeClock τ a
  let O := degreeGateMixedOff G e m n
  let F (W : DegreeGateWord) (q : Offer) : ℝ≥0∞ :=
    1-K.gatedBranchLaw μ (d-W.length-1) (degreeGateWordEnd e W) q
      (K.gatedHit (d-W.length-1) (degreeGateWordEnd e W) q (degreeGateIncoming (L x) s W))
  change (∏ q : ↥O,F q.1.1 q.1.2) ≤ _
  have hFin : (∏ q : ↥O,F q.1.1 q.1.2) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (Finset.prod_le_one' (fun _ _=>tsub_le_self))
  rw [←ENNReal.ofReal_toReal hFin]
  apply ENNReal.ofReal_le_ofReal
  rw [ENNReal.toReal_prod]
  change (∏ q∈O.attach,(F q.1.1 q.1.2).toReal) ≤ _
  rw [Finset.prod_attach O (fun q=> (F q.1 q.2).toReal)]
  refine degree_gate_mixed_off_weight_calibrated T d e p m n hm hn (fun W q=>(F W q).toReal) (L x) s H
    (degreeGateModelQ h) ?_ ?_
  · intro W _
    exact Finset.prod_nonneg (fun _ _=>ENNReal.toReal_nonneg)
  · intro W hW
    have hV := (degree_gate_visit_words_exact T d e p m n hm hn W).mp hW
    have hM := (degree_gate_direct_roster_spec T d e p m.1 m.2).mp hm
    have hN := (degree_gate_direct_roster_spec T d e p n.1 n.2).mp hn
    have hInfo : degreeGateAllowedWord T e p W ∧ N≤d-W.length-1 ∧
        degreeGateIncoming (L x) s W∈Set.Icc 0 1 := by
      rcases hV with hmV|hnV
      · obtain ⟨hW,hLW⟩ := degree_gate_visits_legal T e p m.1 W hM.1 hmV
        exact ⟨hW,by omega,degree_gate_visit_clock_window e m.1 W _ s hs hx.1 hmV⟩
      · obtain ⟨hW,hLW⟩ := degree_gate_visits_legal T e p n.1 W hN.1 hnV
        exact ⟨hW,by omega,degree_gate_visit_clock_window e n.1 W _ s hs hx.2 hnV⟩
    let r : CutEdge g := ⟨degreeGateWordEnd e W,List.mem_toFinset.mpr
      (degree_gate_allowed_word_end_live T g hT e p W he hInfo.1)⟩
    let Z := degreeGateVisitSelected T e p m n W ∪ (degreeGateWordLast p W).toList.toFinset
    obtain ⟨hZ,hZR⟩ := degree_gate_off_path_physical_omit T e p m n W
    rw [hZR]
    exact hCal _ hInfo.2.1 r Z hZ _ hInfo.2.2

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
