module

public import BookPrivateCavitySameMStaticTrueDegreeGateMixedWindow
public import TrueFourCycleIndependentOffFreshNativeNamedHitCalibration
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set Filter JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Any own-path terminal time before root horizon 1 is valid for
the same finite cavity hit calibration. -/
theorem off_fresh_terminal_time_window
    (W : DegreeGateWord) (C : DegreeGateWordOffer→ℝ) (s : ℝ)
    (hs : s∈Set.Icc 0 1) (hP : DegreeGatePositiveSpine C s W) :
    degreeGateIncoming C s W∈Set.Icc 0 1 := by
  induction W generalizing C s with
  | nil => exact hs
  | cons z W ih =>
    obtain ⟨u,v⟩ := z
    obtain ⟨hPos,hUp,hTail⟩ := hP
    exact ih (C∘degreeGatePrependCandidate [(u,v)]) (C ([],u))
      ⟨hPos.le,hUp.trans hs.2⟩ hTail

/-- Apply an actual physical hit cap to both coordinates without
requiring an edge-independent judgement about which phase is reached.
Every local focus and terminal candidate belong to the same host. -/
theorem off_fresh_actual_named_hit_from_uniform
    (g : Graph) (T : Finset Offer) (hT : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (a : ℝ≥0∞) [Fact (a≤1)] (N d : ℕ) (e : Edge) (he : e∈g) (p : Option Offer)
    (m : DegreeGateWordOffer) (hm : m∈degreeGateDirectRoster T d e p)
    (hD : N+m.1.length+1≤d)
    (C : DegreeGateWordOffer→ℝ) (s ρ : ℝ)
    (hs : s∈Set.Icc 0 1) (hP : DegreeGatePositiveSpine C s m.1)
    (hHit : ∀ j≥N,∀ (r : CutEdge g) (q : CutFace T),q∈(physicalCatalog g T hT).offers r→
      ∀ t∈Set.Icc (0:ℝ) 1,
        ((degreeGateEdgeCatalog T).gatedRegularHit (degreeGateFixedTypeClock τ.1 a)
          j r.1 q.1 t).toReal≤ρ) :
    ((degreeGateEdgeCatalog T).gatedRegularHit (degreeGateFixedTypeClock τ.1 a)
      (d-m.1.length-1) (degreeGateWordEnd e m.1) m.2 (degreeGateIncoming C s m.1)).toReal≤ρ := by
  have hM := (degree_gate_direct_roster_spec T d e p m.1 m.2).mp hm
  let r : CutEdge g := ⟨degreeGateWordEnd e m.1,List.mem_toFinset.mpr
    (degree_gate_allowed_word_end_live T g hT e p m.1 he hM.1)⟩
  let q : CutFace T := ⟨m.2,hM.2.2.1⟩
  have hq : q∈(physicalCatalog g T hT).offers r :=
    (mem_physicalCatalog g T hT q r).mpr (JSP960.BookJointSurvival.mem_faceEdges.mpr hM.2.2.2.2)
  exact hHit _ (by omega) r q hq _ (off_fresh_terminal_time_window m.1 C s hs hP)

#print axioms off_fresh_actual_named_hit_from_uniform
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
