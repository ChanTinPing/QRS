module

public import Response.Cube.Offer
public import Response.Cube.Stock
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube.Station
open _root_.Response.Cube.Ideal
open _root_.Response.Cube.Ideal.Clock

variable {d n B : ℕ} {M : Mode d} {X : Space} {t c : ℝ}
    {s u : Station M X t B} {e : Edge d} {k : Fin d}
    {q : Bundle.Slot X (young d n)} {f : others e k ≃ Fin 3}
    {E : Ideal.Experiment X} {R : Multiset (Bundle X)}

def below (q : Bundle.Slot X (young d n)) : Multiset (Bundle X) :=
  Bundle.children (young d n) q

def item (q : Bundle.Slot X (young d n)) : Multiset (Bundle X) :=
  {Bundle.asTriple (young d n) q}

structure Deal (s u : Station M X t B) (e : Edge d) (k : Fin d)
    (q : Bundle.Slot X (young d n)) (f : others e k ≃ Fin 3) : Prop extends After s u where
  keep : ∀ j, s.pending j → j ≠ (e,k) → u.pending j
  result : (u.K = s.K ∧ (∀ ω, u.real ω → ¬query (others e k) ω) ∧
      (∀ z ∈ u.ideal, q z ∉ Ideal.triple d (n+1) t)) ∨
    (u.K = s.K ∪ others e k ∧ Safe M.inside s.K e k ∧ u.C = s.C ∧
      (∀ z, ∀ i : others e k, value (u.a.times z) i.val = (q z (f i)).1))

theorem drawSlot (ht : 0 < t) (hu : t < 1) (p : s.pending (e,k))
    (room : s.K.card+3 ≤ M.base.card+B)
    (supply : s.Stock (item q + R))
    (b : M.Row (samplingAt d ht hu) e s.K) (new : k ∉ b.done)
    (next : ∀ (u : Station M X t B) (f : others e k ≃ Fin 3), Deal s u e k q f →
      u.Stock (below q + R) →
      ∀ r : M.Row (samplingAt d ht hu) e u.K, r.done = insert k b.done →
      u.run E (samplingAt d ht hu) (c+r.total t)) :
    s.run E (samplingAt d ht hu) (c+b.total t) := by
  obtain ⟨l,el⟩ := Quotient.exists_rep R
  apply offer (q:=q) (l:=l) ht hu p room (supply _ (by rw [← el]; simp [item])) b new
  intro u f h
  have a : Deal s u e k q f ∧ u.haveList (Bundle.children (young d n) q ++ l) := by
    rcases h.result with ⟨eq,off,no,av⟩|⟨eq,safe,cs,yes,av⟩
    · exact ⟨⟨h.toAfter,h.keep,.inl ⟨eq,off,no⟩⟩,av⟩
    · exact ⟨⟨h.toAfter,h.keep,.inr ⟨eq,safe,cs,yes⟩⟩,av⟩
  exact next u f a.1 (Stock.of_list a.2 (by rw [← el]; simp [below]))

end Response.Cube.Station
