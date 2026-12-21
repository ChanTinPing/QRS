module

public import Response.Cube.Logbook
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube
open _root_.Response.Cube.Ideal

variable {d : ℕ} {t c : ℝ} {A : Edge d → Prop} {rec : RecordType d}
    {e : Edge d} {k : Fin d} {K : Finset (Edge d)} {C : Finset (Finset (Edge d))}
    {ρ : Ranking K} {X : Space} {E : Ideal.Experiment X} {D L R : Cell X}

abbrev samplingAt (d : ℕ) (ht : 0 < t) (hu : t < 1) :=
  clockSampling d t ht.le hu.le

def logTest (ht : 0 < t) (hu : t < 1) (b : Book (samplingAt d ht hu) A rec e K)
    (ρ : Ranking K) (hk : k ∉ b.done) (h : negative C K) (r : rec K C) (p : Pending A K C e k) :=
  b.append ⟨K,ρ,C⟩ k hk Subset.rfl Subset.rfl ((transcript_pos_iff ht hu ρ).mpr h) r p

/-- Insert a safe or unsafe proposal in the execution. The negative
branch can drop a redundant failed test. On a positive safe branch
the entire relative order is revealed before any further decision. -/
theorem propose (ht : 0 < t) (hu : t < 1)
    (b : Book (samplingAt d ht hu) A rec e K)
    (hk : k ∉ b.done) (h : negative C K) (r : rec K C) (p : Pending A K C e k)
    {G : Objective d} (fork : D.Fork L R (t^3))
    (neg : Runs E (samplingAt d ht hu) G R (transcript K ρ (insert (others e k) C))
      (c + (logTest ht hu b ρ hk h r p).total t))
    (yes : Safe A K e k →
      ∃ f, L.Split (extensions ρ (K ∪ others e k)) f ∧
        ∀ σ ∈ extensions ρ (K ∪ others e k),
          Runs E (samplingAt d ht hu) G (f σ) (transcript (K ∪ others e k) σ C)
            (c + (logTest ht hu b ρ hk h r p).total t))
    (abort : ¬Safe A K e k →
      ∃ U, sound G (fun ω => transcript K ρ C ω ∧ query (others e k) ω) U) :
    Runs E (samplingAt d ht hu) G D (transcript K ρ C) (c + b.total t) := by
  have pos := (transcript_pos_iff ht hu ρ).mpr h
  have lo := pow_nonneg ht.le 3
  have hi := pow_le_one₀ ht.le hu.le (n:=3)
  unfold logTest at neg yes
  rw [Book.append_cost,← add_assoc] at neg
  by_cases good : Safe A K e k
  · obtain ⟨f,hs,ok⟩ := yes good
    apply Runs.test (others e k) lo hi fork
    · rw [positive_rate _ _ _ pos,positive_refinement]
      apply Runs.reveal _ _ _ hs
      intro σ hσ
      have y := ok σ hσ
      rw [Book.append_cost,← add_assoc] at y
      simpa only [Snapshot.fee,ite_eq_left good] using y
    · rw [positive_rate _ _ _ pos,failure_transcript]
      simpa only [Snapshot.fee,ite_eq_left good] using neg
  · obtain ⟨U,ok⟩ := abort good
    apply Runs.discard (others e k) U lo hi fork ok
    rw [positive_rate _ _ _ pos,failure_transcript]
    simpa only [Snapshot.fee,ite_eq_right good] using neg

end Response.Cube
