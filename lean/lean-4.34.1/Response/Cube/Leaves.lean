module

public import Response.Cube.Rooted
@[expose] public section

noncomputable section
open Set MeasureTheory
namespace Response.Cube.Ideal
open Clock Forest

variable {d k b : ℕ} {t c : ℝ} {S : Sampling d} {G : Objective d}
    {K W : Finset (Edge d)} {ρ : Ranking K} {C : Finset (Finset (Edge d))}
    {P : Projection d} {D : Cell P.X}

/-- An overrun is certified by a finite partial exploration of
the actual ideal trees, without assuming a probability inequality. -/
theorem Runs.of_receipt (hd : 4 ≤ d) (ht : 0 < t) (hi : t ≤ 1)
    (U : Region d) (ok : sound G (transcript K ρ C) U) (paid : G.paid c)
    (live : D.set ⊆ (P.start ht hi).set)
    (trace : ∀ z ∈ D.set, ∃ (x : K → ℝ) (B : W → RowData d P.n (d-1)) (a : ℝ),
      Nonempty (Rooted (P.draw z) x B k) ∧ Receipt x t B a ∧ (b:ℝ)-3 ≤ a) :
    Runs (P.task hd ht hi b k) S G D (transcript K ρ C) c := by
  apply Runs.cap_ae U ok paid
  filter_upwards [P.law.quasiMeasurePreserving.ae (clean_ae d P.n)] with z clean
  intro hz
  obtain ⟨x,B,a,⟨r⟩,receipt,ge⟩ := trace z hz
  exact ge.trans (r.over hd ht hi (live hz).2 clean receipt)

theorem Runs.of_merge (hd : 4 ≤ d) (ht : 0 < t) (hi : t ≤ 1)
    (ans : Bool) (ok : sound G (transcript K ρ C) (fun _ => ans = true))
    (paid : G.paid c) (live : D.set ⊆ (P.start ht hi).set)
    (trace : ∀ z ∈ D.set, ∃ (x : K → ℝ) (B : W → RowData d P.n (d-1)),
      Nonempty (Rooted (P.draw z) x B k) ∧ (mergeClear B x t ↔ ans = true)) :
    Runs (P.task hd ht hi b k) S G D (transcript K ρ C) c := by
  have criterion (z) (hz : z ∈ D.set) : z ∈ (P.task hd ht hi b k).success ↔ ans = true := by
    obtain ⟨x,B,⟨r⟩,h⟩ := trace z hz
    exact (r.success (live hz).2).symm.trans h
  apply Runs.answer ans ok paid
  · exact fun eq z hz => (criterion z hz).mpr eq
  · intro eq
    exact Set.disjoint_left.mpr fun z hz hs => Bool.false_ne_true (eq.symm.trans ((criterion z hz).mp hs))

end Response.Cube.Ideal
