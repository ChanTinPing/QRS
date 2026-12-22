module

public import CriticalQueryActualHistoryChernoff
public import CriticalQueryActualRareMarks
@[expose] public section

/-!
# Forced-root support in the genuine triple collision ledger
A forced root is already-retained, so cannot be put into the random old
exposure union as an iid bit. But in the actual FIFO, every retained
neighbor of a root was precisely one of its own first-generation children.
Consequently the only price is its true conditional child-pair count;
the root's probability need not be averaged over contributing paths.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem root_neighbors_exact (G : SimpleGraph V) [DecidableRel G.Adj]
    (D U S : Finset V) (a : V) (ha : a∈S∩U)
    (hPast : NoMissed G D U S) (hS : S⊆D∪U) :
    hostHits G a S = children G a (U.erase a) S := by
  ext z
  simp only [hostHits,children,mem_filter,mem_inter,mem_erase]
  constructor
  · rintro ⟨hzS,haz⟩
    have hd : z∉D := fun h => hPast z h a ha haz.symm
    have hzU : z∈U := (mem_union.mp (hS hzS)).resolve_left hd
    have hne : z≠a := fun h => G.irrefl (v := a) (h ▸ haz)
    exact ⟨hzS,⟨hne,hzU⟩,haz⟩
  · rintro ⟨hzS,_,haz⟩
    exact ⟨hzS,haz⟩

/-- Every already forced root counted against a later actual pair must
have both endpoints in its recorded child set. The same oriented
processed/active pair is indexed only once in P. -/
theorem forced_root_pair_sum_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (S R : Finset V) (P : Finset (V×V))
    (hP : ∀ z∈P,z.1∈S ∧ z.2∈S ∧ z.1≠z.2)
    (L : V→Finset V) (hL : ∀ a∈R, L a=hostHits G a S) :
    (∑ xy∈P, ((R.filter (fun a => G.Adj xy.1 a ∧ G.Adj xy.2 a)).card:ℝ)) ≤
      2*(∑ a∈R, ((L a).card.choose 2:ℝ)) := by
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro a ha
  have hEq : (∑ xy∈P, if G.Adj xy.1 a ∧ G.Adj xy.2 a then (1:ℝ) else 0) =
      ((P.filter (fun xy => G.Adj xy.1 a ∧ G.Adj xy.2 a)).card:ℝ) := by
    simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  rw [hEq,← Nat.cast_ofNat,← Nat.cast_mul,← offDiag_card_eq_twice_choose]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro xy hxy
  obtain ⟨hxy,hx,hy⟩ := mem_filter.mp hxy
  obtain ⟨hsx,hsy,hne⟩ := hP xy hxy
  rw [hL a ha]
  exact mem_offDiag.mpr ⟨mem_filter.mpr ⟨hsx,hx.symm⟩,mem_filter.mpr ⟨hsy,hy.symm⟩,hne⟩

theorem actual_root_child_pairs_after_trace (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (r : ℕ) (ys : List (Observation V)) (hy : feasible W r ys)
    (hp : sliceMean W r (eagerWeight (fun _ => 1) ys) ≠ 0)
    (x : V) (k : ℕ) (hk : (traceCursor W r ys).2=k+1) :
    let U := (traceCursor W r ys).1
    let q := ((k:ℝ)+1)/U.card
    sliceMean W r (eagerWeight (fun S => ((children G x U S).card.choose 2:ℝ)) ys) /
      sliceMean W r (eagerWeight (fun _ => 1) ys) ≤
      ((hostHits G x U).card.choose 2:ℝ)*q^2 := by
  dsimp only
  rw [eager_posterior _ W r ys hy hp,hk]
  have hh := traceCursor_quota W r ys hy
  rw [hk] at hh
  exact actual_positive_pair_mean _ _ k (filter_subset _ _) hh

#print axioms root_neighbors_exact
#print axioms forced_root_pair_sum_le
#print axioms actual_root_child_pairs_after_trace
end
end JSP960.CriticalQuery.FixedSample
