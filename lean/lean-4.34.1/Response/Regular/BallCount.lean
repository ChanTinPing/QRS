module

public import Response.Regular.LostDistance
@[expose] public section

open Finset Real Response.ER Response.ER.Warning
noncomputable section
namespace Response.Regular
variable {V C S : Type} [Fintype V] [Fintype C] [DecidableEq C] [DecidableEq V] [Fintype S]

theorem ball_count (G : Net S V) {bad : Finset S} {g r : ℕ}
    (hg : 0 < g) (hs : G.locallySparse bad g)
    (u : Finset (S → Option C)) (H : (S → Option C) → V → Option C)
    (valid : ∀ m ∈ u, G.Valid m (H m)) (h : V → Option C)
    (close : ∀ m ∈ u, (errors h (H m)).card ≤ r)
    {t : ℝ} (ht : 0 < t) (hl : t ≤ 1) :
    (u.card:ℝ)*t^r ≤
      (t*(Fintype.card C+1:ℝ)+1)^Fintype.card V * 2^(bad.card+Fintype.card S/g) := by
  let A := fun B : Finset V => u.filter fun m => errors h (H m) = B
  have size : (∑ B : Finset V, (A B).card) = u.card := by
    simp only [A,card_filter]
    rw [sum_comm]
    simp
  have wt : (∑ B : Finset V, (t*(Fintype.card C+1:ℝ))^B.card) =
      (t*(Fintype.card C+1:ℝ)+1)^Fintype.card V := by
    simpa using (prod_add (s:= (univ : Finset V)) (fun _ => t*(Fintype.card C+1:ℝ))
      (fun _ => (1:ℝ))).symm
  rw [← size,Nat.cast_sum,Finset.sum_mul,← wt,Finset.sum_mul]
  refine sum_le_sum fun B _ => ?_
  rcases (A B).eq_empty_or_nonempty with e|⟨m,hm⟩
  · rw [e,card_empty,Nat.cast_zero,zero_mul]; positivity
  have e := G.count_range hg hs (A B) H
    (fun _ w => valid _ (mem_filter.mp w).1) B h (by
      intro x hx i hi
      by_contra q
      exact hi ((mem_filter.mp hx).2 ▸ mem_filter.mpr ⟨mem_univ i,q⟩))
  have e' : ((A B).card:ℝ) ≤ (Fintype.card C+1:ℝ)^B.card *
      2^(bad.card+Fintype.card S/g) := by exact_mod_cast e
  have small : B.card ≤ r := (mem_filter.mp hm).2 ▸ close m (mem_filter.mp hm).1
  rw [mul_pow,mul_assoc]
  rw [mul_comm ((A B).card:ℝ)]
  exact mul_le_mul (pow_le_pow_of_le_one ht.le hl small) e' (by positivity) (by positivity)

end Response.Regular
