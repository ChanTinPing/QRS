module

public import Response.Cube.EarlyProposal
public import Response.Cube.StarProposal
@[expose] public section

noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace Response.Cube.Ideal
open Forest

variable {d n : ℕ} {t : ℝ} {S : Sampling d} {G : Objective d} {X Y : Space}
    {W K : Finset (Edge d)} {C : Finset (Finset (Edge d))} {ρ : Ranking K}

theorem launch (a : Clock.Layout X Y W) {D : Cell X} {E : Experiment X}
    (eq : D.set = a.condition (Clock.activeAll W t))
    (next : ∀ σ : Ranking W, ∀ F : Cell X, F.set = a.condition (Clock.bin t σ) →
      Runs E S G F (transcript W σ ∅) 0) : Runs E S G D (query W) 0 := by
  have h : Clock.activeAll W t =ᵐ[(clocks W).μ]
      ⋃ σ ∈ (univ : Finset (Ranking W)), Clock.bin t σ := by
    simpa using Clock.total t W
  obtain ⟨g,split,hg⟩ := a.split (Finset.univ_nonempty_iff.mpr ⟨ranking 1 W⟩) eq h
  have u : rankCell W ∅ univ = query W := by
    funext ω
    simp [rankCell,query,negative]
  rw [← u]
  exact .reveal _ _ _ split (fun σ _ => next σ _ (hg σ))

theorem launch_pair {o : Vertex d} {I : Finset (Fin d)} {i j : Fin d} {Q : Pairs d}
    (frame : StarFrame o I i j Q K ρ C) (cleanK : clean o I i j K)
    (f : roots o i j ≃ Fin 2)
    {D : Cell (pair (clocks K) (sample d n))}
    {E : Experiment (pair (clocks K) (sample d n))}
    (eq : D.set = Clock.bin t ρ ×ˢ live d n t)
    (next : ∀ σ ∈ extensions ρ (K ∪ roots o i j),
      StarFrame o I i j Q (K ∪ roots o i j) σ C →
      (∀ e ∈ roots o i j, ∀ k ≠ e.val.1,
        Pending (blockEdge o I i j) (K ∪ roots o i j) C e k) →
      ∀ F : Cell (pair (clocks K) (sample d n)),
        F.set = (previous (root_fresh frame.left frame.right cleanK).symm f n).condition
          (Clock.bin t σ) → Runs E S G F (transcript (K ∪ roots o i j) σ C) 0) :
    Runs E S G D (positiveCell (transcript K ρ C) o i j) 0 := by
  have u := (root_fresh frame.left frame.right cleanK).symm
  rw [previous_live u f] at eq
  obtain ⟨g,split,hg⟩ := (previous u f n).reveal subset_union_left ρ eq
  change Runs E S G D (fun ω => transcript K ρ C ω ∧ query (roots o i j) ω) 0
  rw [positive_refinement]
  apply Runs.reveal _ _ _ split
  intro σ hσ
  obtain ⟨state,pending⟩ := frame.start cleanK hσ
  exact next σ hσ state pending _ (hg σ)

theorem early_pending (W : Finset (Edge d)) (size : W.card ≤ 2) :
    ∀ e ∈ W, ∀ k ≠ e.val.1, Pending (fun _ => True) W ∅ e k := by
  intro e he k ne
  refine ⟨ne,he,trivial,?_,fun _ => notMem_empty _⟩
  intro sub
  have p := (card_le_card sub).trans size
  rw [others,children_card _ ne] at p
  contradiction

end Response.Cube.Ideal
