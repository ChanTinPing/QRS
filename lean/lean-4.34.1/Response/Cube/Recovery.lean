module

public import Response.Cube.Merge
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube
variable {d : ℕ} {P : Region d → Prop} {T : Region d} {J : Finset (Edge d)}

/-- Partitioning failed histories commutes with the binary split used
to define acceptance. -/
theorem refine_failed {A U V : Region d}
    (l : Refinement P (fun ω => (T ω ∧ A ω) ∧ ¬U ω))
    (r : Refinement P (fun ω => (T ω ∧ ¬A ω) ∧ ¬V ω)) :
    Refinement P (fun ω => T ω ∧ ¬chooseEvent A U V ω) := by
  apply Refinement.cut A
  · convert l using 1
    funext ω
    apply propext
    unfold chooseEvent
    tauto
  · convert r using 1
    funext ω
    apply propext
    unfold chooseEvent
    tauto

theorem refine_restricted {A : Region d}
    (h : Refinement (fun U => Refinement P (fun ω => U ω ∧ A ω)) T) :
    Refinement P (fun ω => T ω ∧ A ω) := by
  induction h with
  | leaf h => exact h
  | @cut T B _ _ ih ik =>
    apply Refinement.cut B
    · convert ih using 1
      funext ω
      apply propext
      tauto
    · convert ik using 1
      funext ω
      apply propext
      tauto

theorem failed_ranks (C : Finset (Finset (Edge d))) (L : Finset (Ranking J))
    (hn : L.Nonempty) (f : Ranking J → QueryTree d) (t : QueryTree d)
    (real : ∀ ω, rankCell J C L ω → (t.real ω ↔ (f (ranking ω.1 J)).real ω))
    (rec : ∀ σ ∈ L, Refinement P (fun ω => transcript J σ C ω ∧ ¬(f σ).real ω)) :
    Refinement P (fun ω => rankCell J C L ω ∧ ¬t.real ω) := by
  apply refine_restricted
  apply refine_ranking C L hn
  intro σ hσ
  apply Refinement.leaf
  convert rec σ hσ using 1
  funext ω
  by_cases h : transcript J σ C ω
  · have a : rankCell J C L ω := ⟨h.1,h.2.symm ▸ hσ⟩
    have eq := real ω a
    rw [h.2] at eq
    simp [eq]
  · simp [h]

/-- At the end of a failed active trial, even a boundary success whose
new clocks are not used can be refined by their order. -/
theorem store_positive {K : Finset (Edge d)} (ρ : Ranking K)
    (C : Finset (Finset (Edge d))) (W : Finset (Edge d))
    (next : ∀ σ : Ranking (K ∪ W), P (transcript (K ∪ W) σ C)) :
    Refinement P (fun ω => transcript K ρ C ω ∧ query W ω) := by
  rw [positive_refinement]
  exact refine_ranking C _ (extensions_nonempty _ _) (fun σ _ => .leaf (next σ))

end Response.Cube
