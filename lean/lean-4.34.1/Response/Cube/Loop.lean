module

public import Response.Cube.Resume
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube.Chart.Board
open _root_.Response.Cube.Ideal
open _root_.Response.Cube.Ideal.Clock

variable {d m n B g j k : ℕ} {W : Finset (Edge d)} {M : Mode d} {X : Space} {t : ℝ}
    {s u v w : Station M X t B} {a : Chart X W (n+1) (m+1)}
    {F : Finset (EventSlot d)} {b : Board a s u} {q : EventSlot d}


variable {c : ℝ} {R : Multiset (Bundle X)} {E : Ideal.Experiment X}

theorem Progress.supply (p : b.Progress g v j F) (mem : q ∈ F)
    (h : v.Stock (b.queue F + R)) :
    v.Stock ((b.branches q (p.sub mem)).child.resources + (b.queue (F.erase q) + R)) := by
  have eq : b.queue F = (b.branches q (p.sub mem)).child.resources + b.queue (F.erase q) := by
    unfold queue
    rw [← sum_erase_add _ b.stockAt mem,add_comm,stockAt,dite_eq_left (p.sub mem)]
  rw [eq,add_assoc] at h
  exact h

theorem Progress.loop (ht : 0 < t) (hu : t < 1)
    (solve : Solve b.hd ht hu E M B n)
    (stop : Limit b.hd b.hm a s g E (samplingAt d ht hu))
    (done : Return b.hd b.hm a s g E (samplingAt d ht hu) R)
    (p : b.Progress g v j F)
    (depth : B+1 ≤ n+j) (small : j ≤ B)
    (paid : M.Ledger (samplingAt d ht hu) t B j c)
    (avail : v.Stock (b.queue F + R)) :
    v.run E (samplingAt d ht hu) c := by
  induction F using Finset.strongInductionOn generalizing v j c with
  | _ F ih =>
    by_cases empty : F = ∅
    · exact done v j c p.travel small paid (by simpa [empty,queue] using avail)
        true (p.clear empty)
    obtain ⟨q,hq,first⟩ := p.earliest (ne_empty_iff_nonempty.mp empty)
    have card : (kids q).card = 3 := children_card _ (event_mem.mp (p.sub hq)).2.1
    apply solve (W:=kids q) (m:=d-2) le_rfl (by omega) (by omega) (by omega) depth small
      (p.fit q hq) (p.supply hq avail) paid
    · intro w k r after le log cap bill
      apply stop w k r (p.travel.toAfter.trans after) le log cap
      intro z hz clean
      obtain ⟨ω,hω⟩ := w.sample
      simpa using p.debit hq first after bill z hz clean ω hω ∅ (empty_subset _) (by simp)
    · intro w k r tr le log stock ans answer
      cases ans with
      | false =>
        have dep : B+1 ≤ n+k := depth.trans (Nat.add_le_add_left
          ((Nat.le_add_right _ _).trans tr.rows) _)
        exact ih _ (erase_ssubset hq) (p.reject hq first tr answer) dep le log stock
      | true =>
        obtain ⟨move,fail⟩ := p.block hq first tr answer
        exact done w k r move le log (stock.trim le_add_self) false fail

end Response.Cube.Chart.Board
