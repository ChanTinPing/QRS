module

public import Response.Cube.StarFrame
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube

abbrev RecordType (d : ℕ) := Finset (Edge d) → Finset (Finset (Edge d)) → Prop

structure Snapshot (d : ℕ) where
  K : Finset (Edge d)
  ρ : Ranking K
  C : Finset (Finset (Edge d))

variable {d : ℕ} {t : ℝ} {S : Sampling d} {A : Edge d → Prop} {rec : RecordType d}
    {e : Edge d} {k : Fin d} {Z : Finset (Edge d)}

def Snapshot.fee (s : Snapshot d) (S : Sampling d) (A : Edge d → Prop)
    (t : ℝ) (e : Edge d) (k : Fin d) :=
  let r := rate S (transcript s.K s.ρ s.C) (others e k)
  if Safe A s.K e k then |r-t^3| else r+t^3

/-- Partial scans count the cost already incurred when the cap stops
a row, including the last test. -/
structure Book (S : Sampling d) (A : Edge d → Prop) (rec : RecordType d)
    (e : Edge d) (Z : Finset (Edge d)) where
  done : Finset (Fin d)
  seen : Fin d → Snapshot d
  grow : ∀ k ∈ done, (seen k).K ⊆ Z
  pos : ∀ k ∈ done, 0 < mass S (transcript (seen k).K (seen k).ρ (seen k).C)
  trace : ∀ k ∈ done, rec (seen k).K (seen k).C
  pending : ∀ k ∈ done, Pending A (seen k).K (seen k).C e k

namespace Book
def start (S : Sampling d) (A : Edge d → Prop) (rec : RecordType d) (e : Edge d)
    (Z : Finset (Edge d)) : Book S A rec e Z :=
  ⟨∅,fun _ => ⟨∅,ranking 1 ∅,∅⟩,by simp,by simp,by simp,by simp⟩

variable (b : Book S A rec e Z)

def total (t : ℝ) := ∑ k ∈ b.done, (b.seen k).fee S A t e k

def append (s : Snapshot d) (k : Fin d) (_new : k ∉ b.done) {Z' : Finset (Edge d)}
    (g : Z ⊆ Z') (g' : s.K ⊆ Z') (pos : 0 < mass S (transcript s.K s.ρ s.C))
    (r : rec s.K s.C) (p : Pending A s.K s.C e k) : Book S A rec e Z' where
  done := insert k b.done
  seen := Function.update b.seen k s
  grow := by
    intro i h
    by_cases a : i = k
    · subst i; rw [Function.update_self]; exact g'
    · rw [Function.update_of_ne a]
      exact (b.grow i ((mem_insert.mp h).resolve_left a)).trans g
  pos := by
    intro i h
    by_cases a : i = k
    · subst i; rw [Function.update_self]; exact pos
    · rw [Function.update_of_ne a]
      exact b.pos i ((mem_insert.mp h).resolve_left a)
  trace := by
    intro i h
    by_cases a : i = k
    · subst i; rw [Function.update_self]; exact r
    · rw [Function.update_of_ne a]
      exact b.trace i ((mem_insert.mp h).resolve_left a)
  pending := by
    intro i h
    by_cases a : i = k
    · subst i; rw [Function.update_self]; exact p
    · rw [Function.update_of_ne a]
      exact b.pending i ((mem_insert.mp h).resolve_left a)

theorem append_cost (s : Snapshot d) (k : Fin d) (new : k ∉ b.done)
    {Z' : Finset (Edge d)} (g : Z ⊆ Z') (g' : s.K ⊆ Z')
    (pos : 0 < mass S (transcript s.K s.ρ s.C))
    (r : rec s.K s.C) (p : Pending A s.K s.C e k) (t : ℝ) :
    (b.append s k new g g' pos r p).total t = b.total t + s.fee S A t e k := by
  simp only [total,append,sum_insert new,Function.update_self]
  rw [add_comm]
  apply congrArg (· + _)
  apply sum_congr rfl
  intro i hi
  rw [Function.update_of_ne (show i ≠ k from fun m => new (m ▸ hi))]

def good := b.done.filter fun k => Safe A (b.seen k).K e k
def bad := b.done.filter fun k => ¬Safe A (b.seen k).K e k

theorem complete : b.good ∪ b.bad = b.done := filter_union_filter_not_eq _ _
theorem proper : e.val.1 ∉ b.good ∪ b.bad := by
  rw [b.complete]
  exact fun h => (b.pending _ h).proper rfl

theorem split_cost (t : ℝ) : b.total t =
    (∑ k ∈ b.good, |rate S (transcript (b.seen k).K (b.seen k).ρ (b.seen k).C)
      (others e k)-t^3|) +
    (∑ k ∈ b.bad, (rate S (transcript (b.seen k).K (b.seen k).ρ (b.seen k).C)
      (others e k)+t^3)) := by
  unfold total good bad Snapshot.fee
  rw [sum_ite]

theorem good_of {b : Book S A rec e Z} (h : k ∈ b.good) :
    Safe A (b.seen k).K e k := (mem_filter.mp h).2

theorem bad_of {b : Book S A rec e Z} (h : k ∈ b.bad) :
    ¬ interiorTest A e k ∨ ¬Disjoint (others e k) (b.seen k).K ∨
      extra e.val.2 e.val.1 k (b.seen k).K := by
  by_contra! n
  exact (mem_filter.mp h).2 ⟨n.1,n.2.1,n.2.2⟩

theorem pending_good (h : k ∈ b.good) : Pending A (b.seen k).K (b.seen k).C e k :=
  b.pending _ (mem_filter.mp h).1

def early (a : Book S (fun _ => True) rowOnly e Z) : EarlyRow S where
  x := e.val.2
  a := e.val.1
  good := a.good
  bad := a.bad
  proper := a.proper
  Z := Z
  K k := (a.seen k).K
  C k := (a.seen k).C
  ρ k := (a.seen k).ρ
  grow := by rw [a.complete]; exact a.grow
  pos := by rw [a.complete]; exact a.pos
  record k h := a.trace k (mem_filter.mp h).1
  once _ h := (a.pending_good h).once (good_of h).inside
  unknown _ h := (good_of h).new
  abort _ h := (bad_of h).resolve_left (fun g => g (fun _ _ => trivial))
  incomplete _ h := (a.pending _ (mem_filter.mp h).1).incomplete

theorem early_cost (a : Book S (fun _ => True) rowOnly e Z) (t : ℝ) :
    a.total t = a.early.realCost t := a.split_cost t

variable {o : Vertex d} {I : Finset (Fin d)} {i j : Fin d} {Q : Pairs d}
abbrev StarBook (S : Sampling d) (o : Vertex d) (I : Finset (Fin d)) (i j : Fin d)
    (Q : Pairs d) (e : Edge d) (Z : Finset (Edge d)) :=
  Book S (blockEdge o I i j) (fun K C => Recorded o I K Q C) e Z

def star (a : StarBook S o I i j Q e Z) (inside : blockEdge o I i j e) :
    Scan S o I i j Q where
  x := e.val.2
  a := e.val.1
  insideRow := inside
  good := a.good
  bad := a.bad
  proper := a.proper
  Z := Z
  K k := (a.seen k).K
  C k := (a.seen k).C
  ρ k := (a.seen k).ρ
  grow := by rw [a.complete]; exact a.grow
  pos := by rw [a.complete]; exact a.pos
  record k h := a.trace k (mem_filter.mp h).1
  block _ h := (good_of h).inside
  once _ h := (a.pending_good h).once (good_of h).inside
  unknown _ h := (good_of h).new
  abort _ h := bad_of h
  incomplete _ h := (a.pending _ (mem_filter.mp h).1).incomplete

theorem star_cost (a : StarBook S o I i j Q e Z) (inside : blockEdge o I i j e) (t : ℝ) :
    a.total t = (a.star inside).realCost t := a.split_cost t

end Book
end Response.Cube
