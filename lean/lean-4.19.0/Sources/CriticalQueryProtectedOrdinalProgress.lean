module

public import CriticalQueryProtectedOrdinalChains
@[expose] public section

/-! Counting the already born vertices of a fixed ancestry chain is an
exact integer state variable. A selected ordinal advances its own chain
by one, while the other chain's progress remains unchanged. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section

private theorem fin_cut_card (m k : ℕ) (hk : k ≤ m) :
    ((univ : Finset (Fin m)).filter (fun j=>j.val < k)).card=k := by
  calc
    _ = (range k).card := by
      apply card_bij (fun j _=>j.val)
      · intro j hj
        exact mem_range.mpr (mem_filter.mp hj).2
      · intro x hx y hy hxy
        exact Fin.ext hxy
      · intro j hj
        have hj' := mem_range.mp hj
        exact ⟨⟨j,hj'.trans_le hk⟩,mem_filter.mpr ⟨mem_univ _,hj'⟩,rfl⟩
    _ = k := card_range k

def ordinalChainProgress {F : AbstractOrdinalFIFO} {m : ℕ}
    (A : OrdinalAncestryChain F m) (known : ℕ) : ℕ :=
  ((univ : Finset (Fin m)).filter (fun j=>A.vertex j.succ < known)).card

theorem ordinal_chain_progress_le {F : AbstractOrdinalFIFO} {m : ℕ}
    (A : OrdinalAncestryChain F m) (known : ℕ) : ordinalChainProgress A known ≤ m := by
  unfold ordinalChainProgress
  exact (card_filter_le _ _).trans_eq (by simp)

theorem ordinal_chain_tail_born_iff {F : AbstractOrdinalFIFO} {m : ℕ}
    (A : OrdinalAncestryChain F m) (known : ℕ) (j : Fin m) :
    A.vertex j.succ < known ↔ j.val < ordinalChainProgress A known := by
  constructor
  · intro h
    have hI : ((univ : Finset (Fin m)).filter (fun k=>k.val < j.val+1))⊆
        ((univ : Finset (Fin m)).filter (fun k=>A.vertex k.succ < known)) := by
      intro k hk
      have hh := (mem_filter.mp hk).2
      have hJ : k.succ ≤ j.succ := by change k.val+1 ≤ j.val+1; omega
      exact mem_filter.mpr ⟨mem_univ _,(A.strictly.monotone hJ).trans_lt h⟩
    have H := card_le_card hI
    rw [fin_cut_card m (j.val+1) j.isLt] at H
    exact H
  · intro h
    by_contra hj
    have hI : ((univ : Finset (Fin m)).filter (fun k=>A.vertex k.succ < known))⊆
        ((univ : Finset (Fin m)).filter (fun k=>k.val < j.val)) := by
      intro k hk
      have hK := (mem_filter.mp hk).2
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      by_contra hi
      have hm : j.succ ≤ k.succ := by change j.val+1 ≤ k.val+1; omega
      exact hj ((A.strictly.monotone hm).trans_lt hK)
    have H := card_le_card hI
    rw [fin_cut_card m j.val j.isLt.le] at H
    exact (not_le_of_gt h) H

def ordinalChainPosition {F : AbstractOrdinalFIFO} {m : ℕ}
    (A : OrdinalAncestryChain F m) (known : ℕ) : Fin (m+1) :=
  ⟨ordinalChainProgress A known,(ordinal_chain_progress_le A known).trans_lt (Nat.lt_succ_self m)⟩

theorem ordinal_chain_position_born {F : AbstractOrdinalFIFO} {m : ℕ}
    (A : OrdinalAncestryChain F m) (known : ℕ) (hStart : A.vertex 0 < known) :
    A.vertex (ordinalChainPosition A known) < known := by
  match h : ordinalChainProgress A known with
  | 0 =>
      have he : ordinalChainPosition A known=0 := by apply Fin.ext; exact h
      rwa [he]
  | j+1 =>
      have hJ : j < m := by
        have hm := ordinal_chain_progress_le A known
        omega
      let J : Fin m := ⟨j,hJ⟩
      have he : ordinalChainPosition A known=J.succ := by apply Fin.ext; exact h
      rw [he,ordinal_chain_tail_born_iff]
      exact h.symm ▸ Nat.lt_succ_self j

theorem chain_progress_unchanged_of_no_new {F : AbstractOrdinalFIFO} {m : ℕ}
    (A : OrdinalAncestryChain F m) (k k' : ℕ) (hkk : k ≤ k')
    (hn : ∀ j : Fin m,¬ (k ≤ A.vertex j.succ ∧ A.vertex j.succ < k')) :
    ordinalChainProgress A k'=ordinalChainProgress A k := by
  unfold ordinalChainProgress
  congr 1
  ext j
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨fun hj=>lt_of_not_ge (fun hle=>hn j ⟨hle,hj⟩),fun hj=>hj.trans_le hkk⟩

theorem chain_progress_advance_the_selected {F : AbstractOrdinalFIFO} {m : ℕ}
    (A : OrdinalAncestryChain F m) (k k' : ℕ) (i : Fin m)
    (h0 : k ≤ A.vertex i.succ) (h1 : A.vertex i.succ < k')
    (huniq : ∀ j : Fin m,k ≤ A.vertex j.succ ∧ A.vertex j.succ < k'→j=i) :
    ordinalChainProgress A k=i.val ∧ ordinalChainProgress A k'=i.val+1 := by
  have hLeft (j : Fin m) : A.vertex j.succ < k ↔ j.val < i.val := by
    constructor
    · intro hj
      by_contra hh
      have hm : i.succ ≤ j.succ := by change i.val+1 ≤ j.val+1; omega
      exact Nat.not_lt_of_ge (h0.trans (A.strictly.monotone hm)) hj
    · intro hj
      by_contra hh
      have hm : j.succ < i.succ := by exact Fin.succ_lt_succ_iff.mpr hj
      have hE := huniq j ⟨Nat.le_of_not_gt hh,(A.strictly hm).trans h1⟩
      exact Nat.lt_irrefl _ (hE ▸ hj)
  have hRight (j : Fin m) : A.vertex j.succ < k' ↔ j.val < i.val+1 := by
    constructor
    · intro hj
      by_contra hh
      have hm : i.succ ≤ j.succ := by change i.val+1 ≤ j.val+1; omega
      have hE := huniq j ⟨h0.trans (A.strictly.monotone hm),hj⟩
      exact hh (hE ▸ Nat.lt_succ_self i.val)
    · intro hj
      have hm : j.succ ≤ i.succ := by change j.val+1 ≤ i.val+1; omega
      exact (A.strictly.monotone hm).trans_lt h1
  constructor
  · unfold ordinalChainProgress
    simp_rw [hLeft]
    exact fin_cut_card m i.val i.isLt.le
  · unfold ordinalChainProgress
    simp_rw [hRight]
    exact fin_cut_card m (i.val+1) i.isLt

#print axioms chain_progress_advance_the_selected
end
end JSP960.CriticalQuery.FixedSample
