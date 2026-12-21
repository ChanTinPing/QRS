module

public import TrueFourCycleIndependentOffNativeSharedUnequalRepeatedPacketMean
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The actual native oriented code uses age order from the birth
edge, not numerical order of the two physical labels. This exact
identity remains valid after a repeated label elsewhere in the chart. -/
theorem off_native_atlas_oriented_letter (C : DegreeGateCoverChart)
    (t : Offer) (ht : t∈C.roster) (f : Edge) (hf : degreeGateBirthChild t f) :
    degreeGateOrientedLabel (C.φ t.a,C.φ t.b) (C.physical t,degreeGatePaintEdge C.φ f) =
      (C.φ t.c,decide (f.1=t.a)) := by
  have hThird : degreeGateThird (degreeGateOrderedState (C.φ t.a,C.φ t.b)) (C.physical t)=C.φ t.c :=
    degree_gate_painted_birth_third C t ht
  have hPhiAB : C.φ t.a≠C.φ t.b := by
    have h : edge (C.φ t.a) (C.φ t.b)∈faceEdges (C.physical t) := by
      rw [off_short_old_painted_sigma_edges C t ht]; simp
    exact (edge_mem_faceEdges_iff.mp h).2.2
  have hPhiBC : C.φ t.b≠C.φ t.c := by
    have h : edge (C.φ t.b) (C.φ t.c)∈faceEdges (C.physical t) := by
      rw [off_short_old_painted_sigma_edges C t ht]; simp
    exact (edge_mem_faceEdges_iff.mp h).2.2
  rcases hf with rfl|rfl
  · simp [degreeGateOrientedLabel,hThird,degreeGatePaintEdge,edge,canonicalEdge]
  · have hNe : edge (C.φ t.b) (C.φ t.c)≠edge (C.φ t.a) (C.φ t.c) := by
      intro h
      rcases edge_eq_iff.mp h with h|h
      · exact hPhiAB h.1.symm
      · exact hPhiBC h.1
    simp [degreeGateOrientedLabel,hThird,degreeGatePaintEdge,edge,canonicalEdge,t.ab.ne.symm] at hNe ⊢
    exact hNe

theorem off_native_atlas_oriented_next (C : DegreeGateCoverChart)
    (t : Offer) (ht : t∈C.roster) (f : Edge) (hf : degreeGateBirthChild t f) :
    degreeGateOrientedNext (C.φ t.a,C.φ t.b)
      (degreeGateOrientedLabel (C.φ t.a,C.φ t.b) (C.physical t,degreeGatePaintEdge C.φ f)) =
      (C.φ f.1,C.φ f.2) := by
  rw [off_native_atlas_oriented_letter C t ht f hf]
  rcases hf with rfl|rfl <;> simp [degreeGateOrientedNext,t.ab.ne.symm]

theorem off_native_atlas_oriented_word (C : DegreeGateCoverChart)
    (s f : Edge) (W : List (Offer×Edge)) (hW : OffShortAtlasArm C s W f) :
    degreeGateOrientedWords (C.φ s.1,C.φ s.2) (offShortAtlasPaintArm C W) =
      W.map (fun z=>(C.φ z.1.c,decide (z.2.1=z.1.a))) := by
  induction hW with
  | empty => rfl
  | step ht hc hTail ih =>
    rename_i t e f W
    simp only [offShortAtlasPaintArm,degreeGateOrientedWords,degreeGateBirthParent,Prod.fst,Prod.snd,
      List.map_cons]
    simp only [offShortAtlasPaintArm] at ih
    rw [off_native_atlas_oriented_next C t ht e hc,ih,off_native_atlas_oriented_letter C t ht e hc]

/-- Once the incoming formal resource stores the common anchor first,
the original (not a relabelled) oriented bits of that suffix are true. -/
theorem off_native_atlas_anchor_bits_true (C : DegreeGateCoverChart)
    (s f : Edge) (W : List (Offer×Edge)) (hW : OffShortAtlasArm C s W f)
    (x : ℕ) (hx : s.1=x) (hKeep : ∀ p∈W,x∈offExposeEndpoints p.2) :
    ∀ j∈degreeGateOrientedWords (C.φ s.1,C.φ s.2) (offShortAtlasPaintArm C W),j.2=true := by
  rw [off_native_atlas_oriented_word C s f W hW]
  induction hW with
  | empty => simp
  | step ht hc hTail ih =>
    rename_i t e f W
    have hx0 : t.a=x := hx
    have hX : x∈offExposeEndpoints e := hKeep _ List.mem_cons_self
    have he : e=(t.a,t.c) := by
      rcases hc with he|he
      · exact he
      · rw [he,←hx0] at hX
        simp only [offExposeEndpoints,Prod.fst,Prod.snd,mem_insert,mem_singleton] at hX
        exact (hX.elim t.ab.ne (t.ab.trans t.bc).ne).elim
    have heX : e.1=x := by simpa only [he] using hx0
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · simp [he]
    · exact ih heX (fun p hp=>hKeep p (List.mem_cons_of_mem _ hp)) j hj

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
