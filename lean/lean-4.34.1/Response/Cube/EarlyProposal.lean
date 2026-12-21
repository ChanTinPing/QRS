module

public import Response.Cube.RootLayout
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube
open _root_.Response.Cube.Ideal
variable {d : ℕ} {t c : ℝ} {e : Edge d} {k : Fin d}
    {K W : Finset (Edge d)} {C : Finset (Finset (Edge d))}
    {ρ : Ranking K} {X Y Z : Space} {E : Ideal.Experiment X} {D : Cell X} {B : ℕ}

theorem early_fallback {S : Sampling d} (T : Region d) :
    sound (earlyGoal S t B W) T (fun ω => W ⊆ early ω) :=
  ⟨fun _ _ a => a, fun _ _ a => a, .leaf trivial⟩

theorem early_proposal (ht : 0 < t) (hu : t < 1)
    (b : Book (samplingAt d ht hu) (fun _ => True) rowOnly e K) (hk : k ∉ b.done)
    (h : negative C K) (r : rowOnly K C) (p : Pending (fun _ => True) K C e k)
    {a : Clock.Layout X Y K} (u : Clock.Unread a (others e k) Z)
    (state : D.set = a.condition (Clock.bin t ρ))
    (neg : ∀ R : Cell X, R.set = (u.fail t).condition (Clock.bin t ρ) →
      negative (insert (others e k) C) K → rowOnly K (insert (others e k) C) →
      Runs E (samplingAt d ht hu) (earlyGoal (samplingAt d ht hu) t B W)
        R (transcript K ρ (insert (others e k) C))
        (c + (logTest ht hu b ρ hk h r p).total t))
    (yes : ∀ s : Safe (fun _ => True) K e k, ∀ σ ∈ extensions ρ (K ∪ others e k),
      negative C (K ∪ others e k) → rowOnly (K ∪ others e k) C →
      ∀ P : Cell X, P.set = (u.grow s.new.symm).condition (Clock.bin t σ) →
        Runs E (samplingAt d ht hu) (earlyGoal (samplingAt d ht hu) t B W)
          P (transcript (K ∪ others e k) σ C)
          (c + (logTest ht hu b ρ hk h r p).total t)) :
    Runs E (samplingAt d ht hu) (earlyGoal (samplingAt d ht hu) t B W)
      D (transcript K ρ C) (c + b.total t) := by
  apply propose_unread ht hu b hk h r p u state
  · intro R hR
    apply neg R hR (negative_step h p.incomplete)
    intro F hF
    rcases mem_insert.mp hF with rfl|f
    · exact ⟨e,p.known,k,p.proper,rfl⟩
    · exact r F f
  · intro s σ hσ
    apply yes s σ hσ (p.success h (early_provenance r) s)
    intro F hF
    obtain ⟨f,hf,l,hl,eq⟩ := r F hF
    exact ⟨f,mem_union.mpr (.inl hf),l,hl,eq⟩
  · exact fun _ => ⟨_,early_fallback _⟩

end Response.Cube
