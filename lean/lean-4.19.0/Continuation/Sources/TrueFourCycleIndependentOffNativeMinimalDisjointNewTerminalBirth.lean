module

public import TrueFourCycleIndependentOffNativeMinimalDisjointOppositeBirths
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- A terminal formal endpoint newer than its fork exit has its
own actual positive birth in that suffix. If the suffix is empty
the old/new test cannot select the new case. -/
theorem off_native_new_terminal_actual_suffix_birth
    (C : DegreeGateCoverChart) (s e : Edge) (W : List (Offer×Edge))
    (hW : OffShortAtlasArm C s W e) (hs : s∈C.graph) (x : ℕ) (hNew : s.2<x)
    (hx : x∈offExposeEndpoints e) :
    ∃ (q : Offer) (t : Edge), (q,t)∈W ∧ q.c=x := by
  induction hW with
  | empty =>
    have hSe := (C.ord _ hs).1
    have hOrd := hx
    simp only [offExposeEndpoints,mem_insert,mem_singleton] at hOrd
    rcases hOrd with h|h
    · exact False.elim (by omega)
    · exact False.elim (by omega)
  | step hm hc hTail ih =>
    rename_i m t e V
    have hNew' : m.b<x := hNew
    have ht : t∈C.graph := by
      have hLive := C.live m hm
      rcases hc with h|h
      · exact h.symm ▸ hLive.2.2
      · exact h.symm ▸ hLive.2.1
    by_cases hn : t.2<x
    · obtain ⟨q,u,hq,heq⟩ := ih ht hn hx
      exact ⟨q,u,List.mem_cons_of_mem _ hq,heq⟩
    · have hxOld : x≤t.2 := le_of_not_gt hn
      obtain ⟨hAt,_⟩ := off_short_actual_atlas_anchor_persistence C t e V hTail x hxOld hx
      have hX : m.c=x := by
        rcases hc with hc|hc <;> rw [hc] at hAt <;>
          simp only [offExposeEndpoints,Prod.fst,Prod.snd,mem_insert,mem_singleton] at hAt
        all_goals have hAB := m.ab; omega
      exact ⟨m,t,List.mem_cons_self,hX⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
