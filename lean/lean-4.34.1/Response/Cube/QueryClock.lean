module

public import Response.Cube.Expose
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube
open _root_.Response.Cube.Ideal

variable {d : ℕ} {t c : ℝ} {A : Edge d → Prop} {rec : RecordType d}
    {e : Edge d} {k : Fin d} {K : Finset (Edge d)} {C : Finset (Finset (Edge d))}
    {ρ : Ranking K} {X Y Z : Space} {E : Ideal.Experiment X} {D : Cell X}

theorem propose_unread (ht : 0 < t) (hu : t < 1)
    (b : Book (samplingAt d ht hu) A rec e K)
    (hk : k ∉ b.done) (h : negative C K) (r : rec K C) (p : Pending A K C e k)
    {G : Objective d} {a : Clock.Layout X Y K} (u : Clock.Unread a (others e k) Z)
    (state : D.set = a.condition (Clock.bin t ρ))
    (neg : ∀ R : Cell X, R.set = (u.fail t).condition (Clock.bin t ρ) →
      Runs E (samplingAt d ht hu) G R (transcript K ρ (insert (others e k) C))
        (c + (logTest ht hu b ρ hk h r p).total t))
    (yes : ∀ s : Safe A K e k, ∀ σ ∈ extensions ρ (K ∪ others e k),
      ∀ P : Cell X, P.set = (u.grow s.new.symm).condition (Clock.bin t σ) →
        Runs E (samplingAt d ht hu) G P (transcript (K ∪ others e k) σ C)
          (c + (logTest ht hu b ρ hk h r p).total t))
    (abort : ¬Safe A K e k →
      ∃ U, sound G (fun ω => transcript K ρ C ω ∧ query (others e k) ω) U) :
    Runs E (samplingAt d ht hu) G D (transcript K ρ C) (c + b.total t) := by
  obtain ⟨L,R,fork,eq,fail⟩ := u.split ρ state ht hu (children_card _ p.proper)
  apply propose ht hu b hk h r p fork (neg R fail) _ abort
  intro s
  rw [state,u.grow_eq s.new.symm] at eq
  obtain ⟨g,split,hg⟩ := (u.grow s.new.symm).reveal subset_union_left ρ eq
  exact ⟨g,split,fun σ hσ => yes s σ hσ (g σ) (hg σ)⟩

end Response.Cube
