module

public import Response.Cube.Solve
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube.Chart
open _root_.Response.Cube.Ideal
open _root_.Response.Cube.Ideal.Clock
open _root_.Response.Cube.Ideal.Forest

variable {d B k : ℕ} {M : Mode d} {t : ℝ}
    {P : Projection d} {s : Station M P.X t B}
    {a : Chart P.X M.group P.n (d-1)}

theorem at_roots (hd : 4 ≤ d) (ht : 0 < t) (hu : t < 1) (depth : B+1 ≤ P.n)
    (one : 1 ≤ M.group.card) (two : M.group.card ≤ 2)
    (initial : s.K.card ≤ M.base.card+2)
    (fit : a.Fits s) (supply : s.Stock (a.resources + 0))
    (live : s.ideal ⊆ (P.start ht hu.le).set)
    (rooted : ∀ z, Nonempty (Rooted (P.draw z) (s.a.times z) (a.data z) k)) :
    s.run (P.task hd ht hu.le B k) (samplingAt d ht hu) 0 := by
  apply solve hd ht hu _ _ _ P.n (by omega) (by omega) one (by omega)
    (g:=0) depth (Nat.zero_le _) fit supply (M.nil _ _ _)
  · intro u j c after bound paid cap bill
    obtain ⟨U,ok⟩ := M.fallback (S:=samplingAt d ht hu) (t:=t) u.valid u.base u.bound u.known
    apply Runs.cap_ae U ok (paid.paid bound)
    filter_upwards [P.law.quasiMeasurePreserving.ae (clean_ae d P.n)] with z clean
    intro hz
    obtain ⟨r⟩ := rooted z
    have on := (live (after.ideal hz)).2
    have reg : a.Clean s z := by
      constructor
      · intro e; rw [r.clock]; exact (clean _).1
      · intro e; rw [r.slots]; exact (clean _).2
    have low : (B:ℝ) - 3 + spend s 0 ≤ spend u j := by
      have le := card_le_card after.sub
      have h : B+s.K.card ≤ j+u.K.card+3 := by unfold alarm at cap; omega
      have h' : (B:ℝ)+s.K.card ≤ (j:ℝ)+u.K.card+3 := by exact_mod_cast h
      unfold spend
      push_cast
      linarith
    have top : fuel hd (by omega) (s.a.times z) (a.data z) t ≤
        counts hd ht hu.le (rowsOf (P.draw z)) := by
      apply root_count hd ht hu.le _ r.side r.inj
      · intro e
        rw [r.slots]
        cases r.side e <;> rfl
      · intro e
        rw [r.clock]
        exact selected_live on _
    change (B:ℝ) - 3 ≤ counts hd ht hu.le (rowsOf (P.draw z))
    linarith [bill z hz reg]
  · intro u j c tr bound paid _ ans res
    apply Runs.answer ans (M.answer u.valid u.base u.bound u.known ans res.real) (paid.paid bound)
    · intro yes z hz
      obtain ⟨r⟩ := rooted z
      exact (r.success (live (tr.ideal hz)).2).mp ((res.ideal z hz).mpr yes)
    · intro no
      apply Set.disjoint_left.mpr
      intro z hz win
      obtain ⟨r⟩ := rooted z
      exact Bool.false_ne_true (no.symm.trans
        ((res.ideal z hz).mp ((r.success (live (tr.ideal hz)).2).mpr win)))

end Response.Cube.Chart
