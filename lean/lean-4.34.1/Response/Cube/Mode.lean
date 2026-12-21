module

public import Response.Cube.Ledger
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube.Mode

variable {d B : ℕ} {M : Mode d} {K : Finset (Edge d)} {ρ : Ranking K}
    {C : Finset (Finset (Edge d))} {k : Fin d} {e : Edge d} {t : ℝ} {S : Sampling d}

theorem facts (h : M.frame K ρ C) : negative C K ∧ M.record K C ∧ ProvedRows M.inside K C := by
  cases M with
  | early W => exact ⟨h.1,h.2,early_provenance h.2⟩
  | star o I i j K₀ Q =>
    change StarFrame o I i j Q K ρ C at h
    exact ⟨h.feasible,h.record,h.provenance⟩

theorem positive (h : M.frame K ρ C) (p : Pending M.inside K C e k)
    (s : Safe M.inside K e k) {σ : Ranking (K ∪ others e k)}
    (ok : σ ∈ extensions ρ (K ∪ others e k)) : M.frame (K ∪ others e k) σ C := by
  cases M with
  | early W =>
    refine ⟨p.success h.1 (early_provenance h.2) s,?_⟩
    intro F hF
    obtain ⟨f,hf,l,hl,eq⟩ := h.2 F hF
    exact ⟨f,mem_union.mpr (.inl hf),l,hl,eq⟩
  | star o I i j K₀ Q => exact StarFrame.positive h p s ok

theorem rejected (h : M.frame K ρ C) (p : Pending M.inside K C e k) :
    ∃ D, (fun ω => transcript K ρ C ω ∧ ¬query (others e k) ω) = transcript K ρ D ∧
      M.frame K ρ D ∧ (D = C ∨ D = insert (others e k) C) := by
  cases M with
  | early W =>
    rw [failure_transcript]
    refine ⟨_,rfl,⟨negative_step h.1 p.incomplete,?_⟩,.inr rfl⟩
    intro F hF
    rcases mem_insert.mp hF with rfl|f
    · exact ⟨e,p.known,k,p.proper,rfl⟩
    · exact h.2 F f
  | star o I i j K₀ Q => exact StarFrame.rejected h p

theorem abort (h : M.frame K ρ C) (p : Pending M.inside K C e k)
    (grow : M.base ⊆ K) (room : K.card+3 ≤ M.base.card+B) :
    ∃ U, sound (M.goal S t B) (fun ω => transcript K ρ C ω ∧ query (others e k) ω) U := by
  cases M with
  | early W => exact ⟨_,early_fallback _⟩
  | star o I i j K₀ Q =>
    change StarFrame o I i j Q K ρ C at h
    exact ⟨_,recover_abort h.left h.right h.ne h.record h.pairs h.late
      p.interior h.support_le grow room⟩

theorem fallback (h : M.frame K ρ C) (grow : M.base ⊆ K)
    (room : K.card ≤ M.base.card+B) (known : M.group ⊆ K) :
    ∃ U, sound (M.goal S t B) (transcript K ρ C) U := by
  cases M with
  | early W => exact ⟨_,early_fallback _⟩
  | star o I i j K₀ Q =>
    change StarFrame o I i j Q K ρ C at h
    exact ⟨_,pair_answer h.left h.right h.ne h.record h.pairs h.late
      h.support_le grow room known false (by simp)⟩

theorem answer (h : M.frame K ρ C) (grow : M.base ⊆ K)
    (room : K.card ≤ M.base.card+B) (known : M.group ⊆ K) (b : Bool)
    (truth : ∀ ω, transcript K ρ C ω → (M.group ⊆ terminal (normalized ω) ↔ b = true)) :
    sound (M.goal S t B) (transcript K ρ C) (fun _ => b = true) := by
  cases M with
  | early W =>
    refine ⟨?_,?_,.leaf trivial⟩
    · intro ω hw hb
      exact subset_inter ((truth ω hw).mpr hb) (known.trans hw.1.1)
    · intro ω hw hb yes
      exact hb ((truth ω hw).mp (yes.trans inter_subset_left))
  | star o I i j K₀ Q =>
    change StarFrame o I i j Q K ρ C at h
    apply pair_answer h.left h.right h.ne h.record h.pairs h.late h.support_le grow room known b
    intro hb ω hw e he
    exact ⟨_,(search_depth _ e).mpr (((truth ω hw).mpr hb) he)⟩

end Response.Cube.Mode
