module

public import Response.Regular.PermutationBalls
@[expose] public section

open Finset Real Response.ER Response.ER.Warning
noncomputable section
namespace Response.Regular
variable {V C S : Type} [Fintype V] [Fintype C] [DecidableEq C] [DecidableEq V] [Fintype S]

theorem near_pairs (G : Net S V) {bad : Finset S} {g r a : ℕ} {δ : ℝ}
    (hg : 0 < g) (hs : G.locallySparse bad g) (hd : δ ≤ 0.001)
    (u : Finset (S → Option C)) (s : Finset ((S → Option C) × (S → Option C)))
    (H : (S → Option C) → V → Option C)
    (valid : ∀ m ∈ u, G.Valid m (H m))
    (mass : ∀ m ∈ u, upperHard (Fintype.card C) δ (H m))
    (expan : ∀ m ∈ u, NoLargeChanges G m (H m) (Fintype.card C) δ r)
    (sub : ∀ p ∈ s, p.1 ∈ u ∧ p.2 ∈ u)
    (size : ∀ p ∈ s, (hardVertices (H p.2)).card ≤ (hardVertices (H p.1)).card + a)
    (near : ∀ p ∈ s, RowNear δ (hardOverlap (Fintype.card C) (H p.1) (H p.2)))
    {t : ℝ} (ht : 0 < t) (hl : t ≤ 1) :
    (s.card:ℝ)*t^(2*r+a) ≤ u.card * (Fintype.card (Equiv.Perm C) *
      ((t*(Fintype.card C+1:ℝ)+1)^Fintype.card V * 2^(bad.card+Fintype.card S/g))) := by
  let A := fun m => u.filter fun n => (m,n) ∈ s
  have e : s.card = ∑ m ∈ u, (A m).card := by
    have b : s ⊆ u ×ˢ u := fun p hp => mem_product.mpr (sub p hp)
    have h : (u ×ˢ u).filter (· ∈ s) = s := by
      ext p
      exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨b h,h⟩⟩
    rw [← congrArg Finset.card h,card_filter,sum_product]
    simp only [A,card_filter]
  rw [e,Nat.cast_sum,Finset.sum_mul,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun m hm => permutation_balls G hg hs (A m) H
    (fun _ h => valid _ (mem_filter.mp h).1) (H m) ?_ ht hl
  intro n hn
  obtain ⟨w,p⟩ := mem_filter.mp hn
  exact near_distance (Nat.cast_nonneg _) hd (valid m hm) (valid n w)
    (mass m hm) (mass n w) (expan m hm) (size (m,n) p) (near (m,n) p)

end Response.Regular
