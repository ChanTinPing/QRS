module

public import CriticalQueryReferenceVisibleOverflow
public import CriticalQueryReferenceRankBins
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable
noncomputable section
variable {J : Type*} [Fintype J]

/-- Visible latch, retaining width/known at the first inactive state
even though padding and a genuine root have the same outer symbol. -/
def referenceLatchedCoordinates (g : ℕ×ℕ→Prop) {W : ℕ} :
    List (VisibleFIFOReport J W) → ℕ×ℕ
  | [] => (0,0)
  | a::h => by
    classical
    let s := referenceLatchedCoordinates g h
    exact if g s then
      match a with
      | none => (1,s.2+1)
      | some m => (s.1-1+visibleBirthCount m,s.2+visibleBirthCount m)
    else s

theorem referenceLatchedCoordinates_active {W : ℕ} (g : ℕ×ℕ→Prop)
    (h : List (VisibleFIFOReport J W)) (ha : g (referenceLatchedCoordinates g h)) :
    referenceLatchedCoordinates g h=visibleFIFOState h := by
  induction h with
  | nil => rfl
  | cons a h ih =>
    by_cases hp : g (referenceLatchedCoordinates g h)
    · have he := ih hp
      cases a <;> simp only [referenceLatchedCoordinates,ite_eq_left hp,he,visibleFIFOState]
    · have hz : ¬g (referenceLatchedCoordinates g (a::h)) := by
        simpa only [referenceLatchedCoordinates,ite_eq_right hp] using hp
      exact (hz ha).elim

/-- The auxiliary decoder only needs genuine exact reports strictly
before the first inactive state. A clipped report exceeding width is
observable before one tries to decode its unknown true birth count. -/
theorem referenceLatchedCoordinates_inactive_of_width {W : ℕ}
    (g : ℕ×ℕ→Prop) (hg : ∀ s,g s→s.1≤W)
    (h : List (VisibleFIFOReport J W)) (a : FIFOColorReport J W)
    (hExit : W<(referenceLatchedCoordinates g h).1-1+visibleBirthCount a) :
    ¬g (referenceLatchedCoordinates g (some a :: h)) := by
  intro hh
  have hz := hh
  rw [referenceLatchedCoordinates] at hz
  dsimp only at hz
  split at hz
  next _ => exact (not_le_of_gt hExit) (hg _ hz)
  next hn => exact hn hz

end
end JSP960.CriticalQuery.Reference
