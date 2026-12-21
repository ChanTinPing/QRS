module

public import TrueFourCycleIndependentOffFreshSolePairRimFibre
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- A fresh physical tip cannot appear at either endpoint of any
painted edge whose two formal endpoints are enrolled. -/
theorem off_fresh_paint_edge_not_fresh_tip
    (φ : ℕ→ℕ) (U : Set ℕ) (w : ℕ) (hw : w∉φ '' U)
    (r : Edge) (h₁ : r.1∈U) (h₂ : r.2∈U) (v : ℕ) :
    degreeGatePaintEdge φ r≠canonicalEdge v w := by
  intro he
  rcases off_fresh_canonical_edge_equal_cases (φ r.1) (φ r.2) v w
    (show canonicalEdge (φ r.1) (φ r.2)=_ from he) with h|h
  · exact hw ⟨r.2,h₂,h.2⟩
  · exact hw ⟨r.1,h₁,h.1⟩

/-- Both degree-gate type exclusions needed by the finite relative
summit, proved from the actual typed cover of the two repeated
terminal-resource addresses. The only excluded τ roots are on the
positive spine or ordinary off-list; descendants keep their law. -/
theorem off_fresh_native_chart_atom_clean
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (T : Finset Offer) (hT : degreeGateTyped S T) (d : ℕ)
    (τ : Offer) (U : Set ℕ) (a b c z : ℕ)
    (ha : a∈U) (hb : a≠b) (hc : a≠c) (hFresh : z∉S.φ '' U)
    (hRep : OffFreshSolePair S.φ U b c) (hZero : 0∈U) (hOne : 1∈U)
    (hFace : τ.edges.toFinset={canonicalEdge (S.φ a) (S.φ b),
      canonicalEdge (S.φ a) z,canonicalEdge (S.φ b) z})
    (p q : Edge) (hp : p∈S.graph) (hq : q∈S.graph)
    (hPL : p=canonicalEdge a b) (hQR : q=canonicalEdge a c)
    (hP : ∀ t∈degreeGateAncestralBirths S hs p hp,t.a∈U ∧ t.b∈U ∧ t.c∈U)
    (hQ : ∀ t∈degreeGateAncestralBirths S hs q hq,t.a∈U ∧ t.b∈U ∧ t.c∈U) :
    let e := degreeGateOrderedState (S.φ 0,S.φ 1)
    let m : DegreeGateWordOffer := (degreeGateResourceAddress S hs p hp,τ)
    let n : DegreeGateWordOffer := (degreeGateResourceAddress S hs q hq,τ)
    let G := degreeGateDirectRoster T d e none
    (∀ o∈degreeGatePositiveSelected G m n,o.2≠τ) ∧
    (∀ o∈degreeGateMixedOff G e m n,o.2≠τ) := by
  intro e m n G
  have hPos (v : Edge) (hv : v∈S.graph)
      (hV : ∀ t∈degreeGateAncestralBirths S hs v hv,t.a∈U ∧ t.b∈U ∧ t.c∈U)
      (o : DegreeGateWordOffer) (ho : DegreeGateStrictCone o (degreeGateResourceAddress S hs v hv)) :
      o.2≠τ := by
    intro hτ
    obtain ⟨t,ht,htype,_,hBirth⟩ := off_fresh_positive_ancestor_has_synthetic_birth S hs v hv o ho
    obtain ⟨hA,hB,hC⟩ := hV t hBirth
    have hI : canonicalEdge (S.φ a) z∈(S.physical t).edges := by
      apply List.mem_toFinset.mp
      rw [htype,hτ,hFace]
      simp
    obtain ⟨r,⟨hr,hR⟩,_⟩ := degree_gate_local_edge_unique S t ht _ hI
    have h₁₂ : r.1∈U ∧ r.2∈U := by
      have he : r=(t.a,t.b) ∨ r=(t.a,t.c) ∨ r=(t.b,t.c) := by
        simpa [Offer.edges,or_comm,or_left_comm,or_assoc] using hr
      rcases he with rfl|rfl|rfl
      · exact ⟨hA,hB⟩
      · exact ⟨hA,hC⟩
      · exact ⟨hB,hC⟩
    exact (off_fresh_paint_edge_not_fresh_tip S.φ U z hFresh r h₁₂.1 h₁₂.2 (S.φ a)) hR
  constructor
  · intro o ho
    rcases (mem_filter.mp ho).2 with h|h
    · exact hPos p hp hP o h
    · exact hPos q hq hQ o h
  · intro o ho hτ
    obtain ⟨hO,hVisit,hM,hN⟩ := mem_filter.mp ho
    have hLift : ∃ r : Edge,∃ hr : r∈S.graph,
        r.1∈U ∧ r.2∈U ∧ degreeGateResourceAddress S hs r hr=o.1 ∧
          degreeGatePaintEdge S.φ r=degreeGateWordEnd e o.1 := by
      rcases hVisit with h|h
      · exact off_fresh_actual_visit_enrolled_lift S hs T hT p hp U hZero hOne hP o.1 h
      · exact off_fresh_actual_visit_enrolled_lift S hs T hT q hq U hZero hOne hQ o.1 h
    obtain ⟨r,hr,h₁,h₂,hAddr,hPaint⟩ := hLift
    have hInc := (degree_gate_direct_roster_spec T d e none o.1 o.2).mp hO
    have hEdge : degreeGatePaintEdge S.φ r∈τ.edges.toFinset :=
      List.mem_toFinset.mpr (hPaint.symm ▸ hτ ▸ hInc.2.2.2.2)
    rw [hFace,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hEdge
    have hRim := (hEdge.resolve_right (fun h=>h.elim
      (off_fresh_paint_edge_not_fresh_tip S.φ U z hFresh r h₁ h₂ (S.φ a))
      (off_fresh_paint_edge_not_fresh_tip S.φ U z hFresh r h₁ h₂ (S.φ b))))
    have hFib := off_fresh_sole_pair_rim_fibre S.φ U a b c hRep ha hb hc r h₁ h₂
      (S.ord r hr).1.le hRim
    rcases hFib with h|h
    · have he : r=p := h.trans hPL.symm
      clear h
      subst r
      exact hM (Or.inl (Prod.ext hAddr.symm hτ))
    · have he : r=q := h.trans hQR.symm
      clear h
      subst r
      exact hN (Or.inl (Prod.ext hAddr.symm hτ))

#print axioms off_fresh_native_chart_atom_clean
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
