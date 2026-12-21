module

public import Response.Cube.ReleaseSlot
public import Response.Cube.Leaves
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube

/-- Both explorations use the same machine. A star trial additionally
carries the pre-existing labels and the previously tested pairs. -/
inductive Mode (d : ℕ)
  | early (W : Finset (Edge d))
  | star (o : Vertex d) (I : Finset (Fin d)) (i j : Fin d)
      (K : Finset (Edge d)) (Q : Pairs d)

namespace Mode
variable {d : ℕ} {S : Sampling d} {M : Mode d} {K J : Finset (Edge d)}
    {e : Edge d} {t c : ℝ} {B n : ℕ}

def base : Mode d → Finset (Edge d)
  | .early _ => ∅
  | .star _ _ _ _ K _ => K

def group : Mode d → Finset (Edge d)
  | .early W => W
  | .star o _ i j _ _ => roots o i j

def inside : Mode d → Edge d → Prop
  | .early _ => fun _ => True
  | .star o I i j _ _ => blockEdge o I i j

def record : Mode d → RecordType d
  | .early _ => rowOnly
  | .star o I _ _ _ Q => fun K C => Recorded o I K Q C

def frame : Mode d → (K : Finset (Edge d)) → Ranking K → Finset (Finset (Edge d)) → Prop
  | .early _ => fun K _ C => negative C K ∧ rowOnly K C
  | .star o I i j _ Q => StarFrame o I i j Q

def goal (M : Mode d) (S : Sampling d) (t : ℝ) (B : ℕ) :=
  match M with
  | .early W => earlyGoal S t B W
  | .star o I i j K Q => pairGoal S t B o I i j K Q

abbrev Row (M : Mode d) (S : Sampling d) (e : Edge d) (K : Finset (Edge d)) :=
  Book S M.inside M.record e K

def widen (b : M.Row S e K) (h : K ⊆ J) : M.Row S e J where
  done := b.done
  seen := b.seen
  grow i hi := (b.grow i hi).trans h
  pos := b.pos
  trace := b.trace
  pending := b.pending

structure Entry (M : Mode d) (S : Sampling d) (B : ℕ) where
  edge : Edge d
  labels : Finset (Edge d)
  row : M.Row S edge labels
  insideRow : M.inside edge
  grow : M.base ⊆ labels
  bound : labels.card ≤ M.base.card + B

def Ledger (M : Mode d) (S : Sampling d) (t : ℝ) (B n : ℕ) (c : ℝ) :=
  ∃ log : Fin n → M.Entry S B, c = ∑ i, (log i).row.total t

theorem nil (M : Mode d) (S : Sampling d) (t : ℝ) (B : ℕ) : M.Ledger S t B 0 0 :=
  ⟨Fin.elim0,by simp⟩

theorem Ledger.add (h : M.Ledger S t B n c) (b : M.Row S e K) (a : M.inside e)
    (g : M.base ⊆ K) (u : K.card ≤ M.base.card + B) :
    M.Ledger S t B (n+1) (c + b.total t) := by
  obtain ⟨l,rfl⟩ := h
  refine ⟨Fin.cons (⟨e,K,b,a,g,u⟩ : M.Entry S B) l,?_⟩
  rw [Fin.sum_univ_succ,add_comm]
  apply congrArg₂ (· + ·)
  · rfl
  · apply sum_congr rfl
    intro i _
    rfl

theorem Ledger.paid (h : M.Ledger S t B n c) (enough : n ≤ B) : (M.goal S t B).paid c := by
  obtain ⟨l,rfl⟩ := h
  cases M with
  | early W =>
    refine ⟨n,enough,fun i => (l i).row.early,fun i => ?_,?_⟩
    · simpa [base,Book.early] using (l i).bound
    · exact sum_congr rfl (fun i _ => Book.early_cost _ _)
  | star o I i j K Q =>
    refine ⟨n,enough,fun i => (l i).row.star (l i).insideRow,fun i => ?_,?_⟩
    · change ((l i).labels \ K).card ≤ B
      have u : (l i).labels.card ≤ K.card + B := (l i).bound
      rw [card_sdiff_of_subset (show K ⊆ (l i).labels from (l i).grow)]
      omega
    · exact sum_congr rfl (fun i _ => Book.star_cost _ _ _)

end Mode
end Response.Cube
