module

public import Response.Cube.Tested
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube.Station
open _root_.Response.Cube.Ideal
open _root_.Response.Cube.Ideal.Clock

variable {d n B : ℕ} {M : Mode d} {X : Space} {t c : ℝ}
    {s : Station M X t B} {e : Edge d} {k : Fin d}
    {q : Bundle.Slot X (young d n)} {l : List (Bundle X)}
    {E : Ideal.Experiment X}

/-- One executable step. The continuation sees the extended log and
the remaining independent subtrees in the original coordinates. -/
theorem offer (ht : 0 < t) (hu : t < 1) (p : s.pending (e,k))
    (room : s.K.card+3 ≤ M.base.card+B)
    (supply : s.haveList (Bundle.asTriple (young d n) q :: l))
    (b : M.Row (samplingAt d ht hu) e s.K) (new : k ∉ b.done)
    (next : ∀ (u : Station M X t B) (f : others e k ≃ Fin 3), Tested s u e k q f l →
      ∀ r : M.Row (samplingAt d ht hu) e u.K, r.done = insert k b.done →
      u.run E (samplingAt d ht hu) (c+r.total t)) :
    s.run E (samplingAt d ht hu) (c+b.total t) := by
  let f := Fintype.equivFinOfCardEq (α:=others e k)
    (show Fintype.card (others e k) = 3 by rw [Fintype.card_coe,others,children_card _ p.proper])
  obtain ⟨Z,a,eq,neg,pos⟩ := Bundle.release (young d n) q f l supply
  let r := logTest ht hu b s.ρ new s.feasible (M.facts s.valid).2.1 p
  apply propose_unread ht hu b new s.feasible (M.facts s.valid).2.1 p a s.state
  · intro D state
    obtain ⟨u,h,hD,hR⟩ := failed eq p (neg t) state
    rw [← hD,← hR]
    exact next u f h (M.widen r h.sub) rfl
  · intro safe σ ok D state
    obtain ⟨u,h,hD,hR⟩ := hit eq p safe room (pos _) ok state
    rw [← hD,← hR]
    exact next u f h (M.widen r h.sub) rfl
  · exact fun _ => M.abort s.valid p s.base room

end Response.Cube.Station
