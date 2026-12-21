module

public import TrueFourCycleIndependentOffNativeMinimalDisjointLiteralBirthCut
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_native_atlas_birth_top_gt_start
    (C : DegreeGateCoverChart) (s e : Edge) (W : List (Offer×Edge))
    (hW : OffShortAtlasArm C s W e) :
    ∀ q∈W,s.2<q.1.c := by
  induction hW with
  | empty => simp
  | step hm hc hV ih =>
    rename_i m t e V
    intro q hq
    have ht := degree_gate_child_top m t hc
    change m.b < q.1.c
    rcases List.mem_cons.mp hq with rfl|hq
    · exact m.bc
    · exact m.bc.trans (ht ▸ ih q hq)

theorem off_native_atlas_birth_top_before_end
    (C : DegreeGateCoverChart) (s e : Edge) (W : List (Offer×Edge))
    (hW : OffShortAtlasArm C s W e) :
    ∀ q∈W,q.1.c≤e.2 := by
  induction hW with
  | empty => simp
  | step hm hc hV ih =>
    rename_i m t e V
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · rw [←degree_gate_child_top m t hc]
      exact off_native_atlas_arm_top_nondecrease C t e V hV
    · exact ih q hq

theorem off_native_atlas_birth_tops_pairwise
    (C : DegreeGateCoverChart) (s e : Edge) (W : List (Offer×Edge))
    (hW : OffShortAtlasArm C s W e) :
    W.Pairwise (fun p q=>p.1.c<q.1.c) := by
  induction hW with
  | empty => simp
  | step hm hc hV ih =>
    rename_i m t e V
    refine List.pairwise_cons.mpr ⟨?_,ih⟩
    intro z hz
    rw [←degree_gate_child_top m t hc]
    exact off_native_atlas_birth_top_gt_start C t e V hV z hz

/-- Empty suffix and common prefix are treated literally: any
birth at or below the exit's formal top cannot occur again in
the post-fork atlas. -/
theorem off_native_atlas_locate_birth_after_common
    (C : DegreeGateCoverChart) (s m e : Edge) (L R : List (Offer×Edge))
    (hL : OffShortAtlasArm C s L m) (hR : OffShortAtlasArm C m R e)
    (q : Offer×Edge) (hq : q∈L++R) :
    (q∈L ↔ q.1.c≤ m.2) ∧ (q∈R ↔ m.2<q.1.c) := by
  have hLo := off_native_atlas_birth_top_before_end C s m L hL q
  have hHi := off_native_atlas_birth_top_gt_start C m e R hR q
  constructor
  · refine ⟨hLo,fun h=>?_⟩
    exact (List.mem_append.mp hq).elim id (fun hq=>False.elim ((not_lt_of_ge h) (hHi hq)))
  · refine ⟨hHi,fun h=>?_⟩
    exact (List.mem_append.mp hq).elim (fun hq=>False.elim ((not_le_of_gt h) (hLo hq))) id

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
