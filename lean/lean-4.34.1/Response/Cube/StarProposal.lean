module

public import Response.Cube.RootLayout
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube
open _root_.Response.Cube.Ideal
variable {d : ℕ} {t c : ℝ} {o : Vertex d} {I : Finset (Fin d)} {i j k : Fin d}
    {Q : Pairs d} {e : Edge d} {K K₀ : Finset (Edge d)} {C : Finset (Finset (Edge d))}
    {ρ : Ranking K} {X Y Z : Space} {E : Ideal.Experiment X} {D : Cell X} {B : ℕ}

/-- One real star proposal, with the positive and negative history
invariants and the recovery of discarded positives discharged. -/
theorem star_proposal (ht : 0 < t) (hu : t < 1)
    (b : Book.StarBook (samplingAt d ht hu) o I i j Q e K) (hk : k ∉ b.done)
    (h : StarFrame o I i j Q K ρ C)
    (p : Pending (blockEdge o I i j) K C e k)
    (grow : K₀ ⊆ K) (room : K.card+3 ≤ K₀.card+B)
    {a : Clock.Layout X Y K} (u : Clock.Unread a (others e k) Z)
    (state : D.set = a.condition (Clock.bin t ρ))
    (neg : ∀ R : Cell X, R.set = (u.fail t).condition (Clock.bin t ρ) →
      ∀ C', StarFrame o I i j Q K ρ C' →
      (∀ f l, Pending (blockEdge o I i j) K C f l → (f,l) ≠ (e,k) →
        Pending (blockEdge o I i j) K C' f l) →
      Runs E (samplingAt d ht hu) (pairGoal (samplingAt d ht hu) t B o I i j K₀ Q)
        R (transcript K ρ C')
        (c + (logTest ht hu b ρ hk h.feasible h.record p).total t))
    (yes : ∀ s : Safe (blockEdge o I i j) K e k, ∀ σ ∈ extensions ρ (K ∪ others e k),
      StarFrame o I i j Q (K ∪ others e k) σ C →
      ∀ P : Cell X, P.set = (u.grow s.new.symm).condition (Clock.bin t σ) →
        Runs E (samplingAt d ht hu) (pairGoal (samplingAt d ht hu) t B o I i j K₀ Q)
          P (transcript (K ∪ others e k) σ C)
          (c + (logTest ht hu b ρ hk h.feasible h.record p).total t)) :
    Runs E (samplingAt d ht hu) (pairGoal (samplingAt d ht hu) t B o I i j K₀ Q)
      D (transcript K ρ C) (c + b.total t) := by
  apply propose_unread ht hu b hk h.feasible h.record p u state
  · intro R hR
    obtain ⟨C',eq,h',cases⟩ := h.rejected p
    rw [← failure_transcript,eq]
    apply neg R hR C' h'
    intro f l q ne
    rcases cases with rfl|rfl
    · exact q
    · exact p.after_no q ne
  · exact fun s σ hσ => yes s σ hσ (h.positive p s hσ)
  · intro _
    exact ⟨_,recover_abort h.left h.right h.ne h.record h.pairs h.late
      p.interior h.support_le grow room⟩

end Response.Cube
