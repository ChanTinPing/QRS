module

public import Response.Cube.Focus
@[expose] public section

noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace Response.Cube.Ideal.Clock
variable {d : ℕ} {K : Finset (Edge d)} {e f : Edge d}
    {ρ : Ranking K} {C : Finset (Finset (Edge d))} {ω : Outcome d}
    {X Y : Space} {t : ℝ}

def value (x : K → ℝ) (e : Edge d) := if h : e ∈ K then x ⟨e,h⟩ else 0

theorem agrees (x : K → ℝ) (h : e ∈ K) : value x e = x ⟨e,h⟩ := by
  rw [value,dite_eq_left h]

theorem alignment (a : Layout X Y K) {z : X.Ω}
    (ideal : z ∈ a.condition (bin t ρ)) (real : transcript K ρ C ω) :
    (subsequence ω.1 K).Pairwise (fun i j => value (a.times z) i < value (a.times z) j) := by
  have h : (fun i : K => value (a.times z) i.val) = a.times z :=
    funext fun i => agrees _ i.property
  rw [← rank_order,h,real.2]
  exact ideal.1.2

theorem before_iff {u : Edge d → ℝ} {π : Order d} {l r : List (Edge d)}
    (p : (subsequence π K).Pairwise (fun i j => u i < u j)) (he : e ∈ K) (hf : f ∈ K)
    (eq : schedule π = l ++ e :: r) : f ∈ l ↔ u f < u e := by
  rw [subsequence,eq,List.filter_append,List.filter_cons_of_pos (by simp [he])] at p
  have q := List.pairwise_append.mp p
  constructor
  · intro h
    exact q.2.2 f (List.mem_filter.mpr ⟨h,decide_eq_true hf⟩) e (by simp)
  · intro h
    have a := mem_schedule π f
    rw [eq,List.mem_append,List.mem_cons] at a
    rcases a with g|rfl|g
    · exact g
    · exact False.elim ((lt_irrefl _) h)
    · exact False.elim (not_lt.mpr h.le ((List.pairwise_cons.mp q.2.1).1 f
        (List.mem_filter.mpr ⟨g,decide_eq_true hf⟩)))

theorem normalized_restriction (h : K ⊆ ω.2) :
    subsequence (normalized ω) K = subsequence ω.1 K := by
  let p := fun e => decide (e ∈ ω.2)
  let q := fun e => decide (e ∈ K)
  have yes : (fun e => q e && p e) = q := by
    funext e
    by_cases m : e ∈ K
    · simp [p,q,h m,m]
    · simp [q,m]
  have no : (fun e => q e && !(p e)) = fun _ => false := by
    funext e
    by_cases m : e ∈ K
    · simp [p,q,h m,m]
    · simp [q,m]
  rw [subsequence,schedule_normalized,front,List.filter_append,List.filter_filter,
    List.filter_filter]
  rw [yes,no]
  simp [subsequence,q]

/-- Uniformly on the real and ideal cells, a candidate factor is a
possible blocker exactly when all its clocks precede its parent.
Both statements use the same fixed, revealed ranking. -/
theorem potential_block (a : Layout X Y K) {z : X.Ω}
    (ideal : z ∈ a.condition (bin t ρ)) (real : transcript K ρ C ω)
    (he : e ∈ K) {W : Finset (Edge d)} (known : W ⊆ K)
    {l r : List (Edge d)} (eq : schedule (normalized ω) = l ++ e :: r) :
    (∀ f ∈ W, f ∈ l) ↔ ∀ f ∈ W, value (a.times z) f < value (a.times z) e := by
  have m := alignment a ideal real
  rw [← normalized_restriction real.1.1] at m
  exact forall_congr' fun _ => forall_congr' fun h => before_iff m he (known h) eq

end Response.Cube.Ideal.Clock
