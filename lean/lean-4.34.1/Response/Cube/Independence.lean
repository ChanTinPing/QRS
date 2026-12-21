module

public import Response.Cube.Registry
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube.Chart
open _root_.Response.Cube.Ideal
open _root_.Response.Cube.Ideal.Clock

variable {d m n B : ℕ} {W : Finset (Edge d)} {M : Mode d} {X : Space} {t : ℝ}
    {s u : Station M X t B} {a : Chart X W (n+1) m} {A : Finset (Loc W m)}

theorem Tape.separate (h : Tape a s u A) (fit : a.Fits s) (i j : Loc W m)
    (hi : i ∈ A) (hj : j ∈ A) (ne : i ≠ j)
    (on : kids (a.event i) ⊆ u.K) (on' : kids (a.event j) ⊆ u.K) :
    Disjoint (kids (a.event i)) (kids (a.event j)) := by
  induction h with
  | start => simp at hi
  | @step u v P k f prev new test ih =>
    have old (l : Loc W m) (mem : l ∈ P) (yes : kids (a.event l) ⊆ v.K) :
        kids (a.event l) ⊆ u.K := by
      rcases prev.status fit mem with r|r
      · exact False.elim ((denied v.feasible (fun ω hw => r.1 ω (test.real ω hw))) yes)
      · exact r.known
    have fresh (yes : kids (a.event k) ⊆ v.K) : Disjoint (kids (a.event k)) u.K := by
      rcases test.result with ⟨_,off,_⟩|⟨_,safe,_⟩
      · exact False.elim (denied v.feasible off yes)
      · exact safe.new
    rcases mem_insert.mp hi with rfl|a'
    · have b := (mem_insert.mp hj).resolve_left (Ne.symm ne)
      exact disjoint_of_subset_right (old j b on') (fresh on)
    rcases mem_insert.mp hj with rfl|b'
    · exact (disjoint_of_subset_right (old i a' on) (fresh on')).symm
    exact ih a' b' (old i a' on) (old j b' on')

end Response.Cube.Chart
