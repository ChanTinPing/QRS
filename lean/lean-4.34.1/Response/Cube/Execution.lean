module

public import Response.Cube.Simulation
@[expose] public section

noncomputable section
open Set MeasureTheory
namespace Response.Cube.Ideal

/-- A finite execution on pairs of cells. No acceptance probability
or overflow probability is an input. Leaves only compare sets. -/
inductive Runs {X : Space} {d : ℕ} (E : Experiment X) (S : Sampling d) (G : Objective d) :
    Cell X → Region d → ℝ → Prop where
  | answer {D : Cell X} {T c} (b : Bool) (ok : sound G T (fun _ => b = true)) (paid : G.paid c)
      (yes : b = true → D.set ⊆ E.success)
      (no : b = false → Disjoint D.set E.success) : Runs E S G D T c
  | cap {D : Cell X} {T c} (U : Region d) (ok : sound G T U) (paid : G.paid c)
      (over : D.set ⊆ E.excessive) : Runs E S G D T c
  | test {D L R : Cell X} {T : Region d} {c p : ℝ} (W : Finset (Edge d)) (hp : 0 ≤ p) (hu : p ≤ 1)
      (h : D.Fork L R p)
      (pos : Runs E S G L (fun ω => T ω ∧ query W ω)
        (c + |probability S T (query W) p-p|))
      (neg : Runs E S G R (fun ω => T ω ∧ ¬query W ω)
        (c + |probability S T (query W) p-p|)) : Runs E S G D T c
  | discard {D L R : Cell X} {T : Region d} {c p : ℝ} (W : Finset (Edge d)) (U : Region d)
      (hp : 0 ≤ p) (hu : p ≤ 1) (h : D.Fork L R p)
      (ok : sound G (fun ω => T ω ∧ query W ω) U)
      (neg : Runs E S G R (fun ω => T ω ∧ ¬query W ω)
        (c + (probability S T (query W) p+p))) : Runs E S G D T c
  | reveal {D : Cell X} {c} (J : Finset (Edge d)) (C : Finset (Finset (Edge d)))
      (M : Finset (Ranking J)) {f : Ranking J → Cell X} (split : D.Split M f)
      (next : ∀ σ ∈ M, Runs E S G (f σ) (transcript J σ C) c) :
        Runs E S G D (rankCell J C M) c

theorem Runs.sim {X : Space} {d : ℕ} {E : Experiment X} {S : Sampling d} {G : Objective d}
    {D : Cell X} {T : Region d} {c : ℝ} (r : Runs E S G D T c) :
    E.sim S G D T c := by
  induction r with
  | answer b ok paid yes no => exact E.answer b ok paid yes no
  | cap U ok paid over => exact E.cap U ok paid over
  | test W hp hu h _ _ pos neg => exact E.test W hp hu h pos neg
  | discard W U hp hu h ok _ neg => exact E.discard W U hp hu h ok neg
  | reveal J C M split _ next => exact E.reveal J C M split next

end Response.Cube.Ideal
