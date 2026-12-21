module

public import Response.Cube.Loop
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube.Chart
open _root_.Response.Cube.Ideal
open _root_.Response.Cube.Ideal.Clock

/-- Executable finite merging, by induction on the remaining tree depth.
Inside one level the slot scan and the candidate loop use strictly
decreasing finite sets. -/
theorem solve {d : ℕ} {X : Space} {t : ℝ} (hd : 4 ≤ d) (ht : 0 < t) (hu : t < 1)
    (E : Ideal.Experiment X) (M : Mode d) (B n : ℕ) : Solve hd ht hu E M B n := by
  induction n with
  | zero =>
    intro m W hm upper one three g c s a R depth small
    omega
  | succ n ih =>
    intro m W hm upper one three g c s a R depth small fit avail paid stop done
    cases m with
    | zero => omega
    | succ m =>
      by_cases room : g + W.card ≤ B
      · apply group_scan ht hu fit avail paid
        · intro u A tape full r log
          exact stop u _ _ tape.after room log (.inr ⟨by omega,full⟩)
            (tape.movement hd hm upper g).bill
        · intro u tape stock r log
          let b : Board a s u := ⟨hd,hm,upper,fit,tape,fun _ h => Classical.choice (tape.branch fit h)⟩
          exact (Board.Progress.start b g).loop ht hu ih stop done (by omega) room log (b.supply stock)
      · apply stop s g c (Station.After.refl _) small paid (.inl (by omega))
        intro z hz clean
        exact le_add_of_nonneg_right (sum_nonneg fun _ _ => layer_nn _ _ _ _ _ _)

end Response.Cube.Chart
