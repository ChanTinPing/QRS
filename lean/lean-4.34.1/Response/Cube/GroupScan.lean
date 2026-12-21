module

public import Response.Cube.Tape
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube.Chart
open _root_.Response.Cube.Ideal
open _root_.Response.Cube.Ideal.Clock

variable {d m n B g : ℕ} {W : Finset (Edge d)} {M : Mode d} {X : Space} {t c : ℝ}
    {s : Station M X t B} {a : Chart X W (n+1) m}
    {E : Ideal.Experiment X} {R : Multiset (Bundle X)}

/-- Scan every direction of every row unless the next test would
risk exceeding the label budget. Both continuations receive a cost
ledger, including partial rows and rows not yet started. -/
theorem group_scan (ht : 0 < t) (hu : t < 1) (fit : a.Fits s)
    (sup : s.Stock (a.resources + R)) (past : M.Ledger (samplingAt d ht hu) t B g c)
    (stop : ∀ u A, Tape a s u A → M.base.card+B < u.K.card+3 →
      ∀ r, M.Ledger (samplingAt d ht hu) t B (g+W.card) r → u.run E (samplingAt d ht hu) r)
    (done : ∀ u, Tape a s u univ → u.Stock (a.left univ + R) →
      ∀ r, M.Ledger (samplingAt d ht hu) t B (g+W.card) r → u.run E (samplingAt d ht hu) r) :
    s.run E (samplingAt d ht hu) c := by
  have loop (i : ℕ) (u : Station M X t B) (A : Finset (Loc W m))
      (small : (univ \ A).card ≤ i) (tape : Tape a s u A)
      (stock : u.Stock (a.inventory A R))
      (b : Batch a u (samplingAt d ht hu) A) :
      u.run E (samplingAt d ht hu) (c+b.total) := by
    induction i generalizing u A
    all_goals
      by_cases room : u.K.card+3 ≤ M.base.card+B
      · by_cases full : A = univ
        · subst A
          exact done u tape (by simpa [inventory,need] using stock) _ (b.commit fit.inside past)
        · have ne : (univ \ A).Nonempty :=
            sdiff_nonempty.mpr (fun h => full (Subset.antisymm (subset_univ _) h))
          obtain ⟨j,hj⟩ := ne
          have lt : (univ \ insert j A).card < (univ \ A).card := by
            apply card_lt_card
            refine ⟨sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _),?_⟩
            intro h
            exact (mem_sdiff.mp (h hj)).2 (mem_insert_self _ _)
          first
          | omega
          | rename_i i ih
            apply batch_step ht hu fit tape (mem_sdiff.mp hj).2 room stock b
            intro v h av r
            exact ih v _ (by omega) h av r
      · exact stop u A tape (lt_of_not_ge room) _ (b.commit fit.inside past)
  have start := loop _ s ∅ le_rfl .start
    (by simpa [inventory,left] using a.unpack sup) (Batch.start a s (samplingAt d ht hu))
  simpa only [Batch.start_cost,add_zero] using start

end Response.Cube.Chart
