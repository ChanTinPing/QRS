module

public import Response.Cube.Frontier
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube

variable {d : ℕ} {o : Vertex d} {I : Finset (Fin d)}
    {i j k : Fin d} {Q : Pairs d} {e : Edge d}
    {K : Finset (Edge d)} {ρ : Ranking K} {C : Finset (Finset (Edge d))}

/-- The original tested-pair set remains fixed throughout a single
active trial. New pairs are committed by recovery at its leaves. -/
structure StarFrame (o : Vertex d) (I : Finset (Fin d)) (i j : Fin d) (Q : Pairs d)
    (K : Finset (Edge d)) (ρ : Ranking K) (C : Finset (Finset (Edge d))) : Prop where
  left : i ∈ I
  right : j ∈ I
  ne : i ≠ j
  fresh : ({i,j} : Finset (Fin d)) ∉ Q
  pairs : eligible I Q
  record : Recorded o I K Q C
  late : ∀ ω, transcript K ρ C ω → inactiveStar o I ω
  support_le : ∀ e ∈ K, (support o I e).card ≤ 3
  feasible : negative C K

namespace StarFrame
variable (h : StarFrame o I i j Q K ρ C)

include h

theorem provenance : ProvedRows (blockEdge o I i j) K C :=
  pair_provenance h.left h.right h.pairs h.fresh h.record

theorem no_active_spokes (l : Fin d) (hl : l ∈ I) : side o l ∉ K := by
  obtain ⟨σ,eq,_⟩ := rank_unique 1 K ρ
  exact h.late (liftPerm K σ * 1,K) ⟨⟨Subset.rfl,h.feasible⟩,eq⟩ l hl

theorem extend {W : Finset (Edge d)}
    (feasible : negative C (K ∪ W))
    (sup : ∀ f ∈ K ∪ W, (support o I f).card ≤ 3)
    {σ : Ranking (K ∪ W)} (ok : σ ∈ extensions ρ (K ∪ W)) :
    StarFrame o I i j Q (K ∪ W) σ C := by
  refine ⟨h.left,h.right,h.ne,h.fresh,h.pairs,
    recorded_grow h.record subset_union_left Subset.rfl,?_,sup,feasible⟩
  intro ω hw
  exact h.late ω ⟨⟨subset_union_left.trans hw.1.1,hw.1.2⟩,
    (extension_iff subset_union_left ω.1).mp (hw.2.symm ▸ ok)⟩

theorem start (cleanK : clean o I i j K)
    {σ : Ranking (K ∪ roots o i j)} (ok : σ ∈ extensions ρ (K ∪ roots o i j)) :
    StarFrame o I i j Q (K ∪ roots o i j) σ C ∧
      ∀ f ∈ roots o i j, ∀ l ≠ f.val.1,
        Pending (blockEdge o I i j) (K ∪ roots o i j) C f l := by
  constructor
  · refine h.extend (activate_feasible h.feasible h.record h.left h.right h.ne h.fresh cleanK)
      ?_ ok
    intro f hf
    rcases mem_union.mp hf with a|b
    · exact h.support_le f a
    · have sub := inside_support (root_block o I h.ne _ b)
      rw [edge_base] at sub
      exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  · exact fun _ hf _ proper => pending_roots h.provenance
      (account_roots h.left h.right h.ne cleanK (h.no_active_spokes _ h.left)
        (h.no_active_spokes _ h.right))
      (root_fresh h.left h.right cleanK) (root_block o I h.ne) hf proper

theorem positive (p : Pending (blockEdge o I i j) K C e k)
    (s : Safe (blockEdge o I i j) K e k)
    {σ : Ranking (K ∪ others e k)} (ok : σ ∈ extensions ρ (K ∪ others e k)) :
    StarFrame o I i j Q (K ∪ others e k) σ C :=
  h.extend (p.success h.feasible h.provenance s) (register_support p.interior h.support_le) ok

/-- A spoke has already failed at initialization. Repeating a test
that contains it does not enlarge the list of failed triples. -/
theorem rejected (p : Pending (blockEdge o I i j) K C e k) :
    ∃ D, (fun ω => transcript K ρ C ω ∧ ¬query (others e k) ω) = transcript K ρ D ∧
      StarFrame o I i j Q K ρ D ∧ (D = C ∨ D = insert (others e k) C) := by
  rw [failure_transcript]
  by_cases a : ∀ l ∈ I, side o l ∉ face e k
  · have r := record_row h.record p.interior h.left h.right p.proper
      (by rw [edge_base]; exact p.known) a
    refine ⟨_,rfl,⟨h.left,h.right,h.ne,h.fresh,h.pairs,r,?_,h.support_le,
      negative_step h.feasible p.incomplete⟩,.inr rfl⟩
    intro ω hω
    rw [← failure_transcript] at hω
    exact h.late ω hω.1
  · push Not at a
    obtain ⟨l,hl,he⟩ := a
    rw [face_eq] at he
    have m : side o l ∈ others e k := (mem_insert.mp he).resolve_left (fun u =>
      h.no_active_spokes l hl (u.symm ▸ p.known))
    exact ⟨C,negative_automatic _ h.late hl m,h,.inl rfl⟩

end StarFrame
end Response.Cube
