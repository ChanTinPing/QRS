module

public import CriticalQueryTrueResidualForestChordNearCount
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- Orient a physical chord from cut piece a to cut piece b. -/
def forestCrossingChord (root : V→V) (a b : V) (e : V×V) : Prop :=
  (root e.1=a ∧ root e.2=b) ∨ (root e.1=b ∧ root e.2=a)

def forestOrientChord (root : V→V) (a : V) (e : V×V) : V×V :=
  if root e.1=a then e else e.swap

theorem forest_orient_chord_roots (root : V→V) (a b : V) (hab : a≠b)
    (e : V×V) (he : forestCrossingChord root a b e) :
    root (forestOrientChord root a e).1=a ∧ root (forestOrientChord root a e).2=b := by
  rcases he with h|h
  · simpa [forestOrientChord,h.1] using h
  · have hn : root e.1≠a := by rw [h.1]; exact hab.symm
    simpa [forestOrientChord,hn] using And.intro h.2 h.1

/-- Always possible to place one of these two cut pieces second so
the two tests are paid at distinct reads, even if the chords share
an endpoint. Distinctness is imposed on unordered chords. -/
theorem forest_two_crossing_chords_distinct_reads (root : V→V) (a b : V)
    (hab : a≠b) (e f : V×V)
    (he : forestCrossingChord root a b e) (hf : forestCrossingChord root a b f)
    (hEF : e≠f) (hSwap : e≠f.swap) :
    ((forestOrientChord root a e).2≠(forestOrientChord root a f).2) ∨
      ((forestOrientChord root b e).2≠(forestOrientChord root b f).2) := by
  by_contra! h
  rcases e with ⟨x,y⟩
  rcases f with ⟨w,z⟩
  rcases he with ⟨hea,heb⟩|⟨heb,hea⟩ <;>
    rcases hf with ⟨hfa,hfb⟩|⟨hfb,hfa⟩
  · simp [forestOrientChord,hea,hfa,hab] at h
    exact hEF (Prod.ext h.2 h.1)
  · simp [forestOrientChord,hea,hfa,hfb,hab,hab.symm] at h
    exact hSwap (Prod.ext h.2 h.1)
  · simp [forestOrientChord,hea,heb,hfa,hab,hab.symm] at h
    exact hSwap (Prod.ext h.1 h.2)
  · simp [forestOrientChord,heb,hfb,hab.symm] at h
    exact hEF (Prod.ext h.1 h.2)
end
end JSP960.CriticalQuery.FixedSample
