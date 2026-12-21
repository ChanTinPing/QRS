module

public import CriticalQueryFixedTimeFactorial
@[expose] public section

/-!
# Near-time factorial triples: O(K²(W+1)) tests, not the O(K³) old–old sum
Every actual live conflict has a pair of birth indices at distance ≤W.
This counts each sorted triple of indices, including equal indices.
Its pinned multiplicities are then charged by the true conditional
factorial budget, so no reference label mixing theorem is required.
-/
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section

abbrev Times := ℕ×ℕ×ℕ

def allBirthTimes (n : ℕ) : Finset Times :=
  range n ×ˢ (range n ×ˢ range n)

def leftNearTimes (n W : ℕ) : Finset Times :=
  (allBirthTimes n).filter (fun a => a.1≤a.2.1 ∧ a.2.1-a.1≤W)

def rightNearTimes (n W : ℕ) : Finset Times :=
  (allBirthTimes n).filter (fun a => a.2.1≤a.2.2 ∧ a.2.2-a.2.1≤W)

def sortedNearTimes (n W : ℕ) : Finset Times :=
  ((leftNearTimes n W)∪(rightNearTimes n W)).filter
    (fun a => a.1≤a.2.1 ∧ a.2.1≤a.2.2)

theorem leftNearTimes_card (n W : ℕ) : (leftNearTimes n W).card≤n*(W+1)*n := by
  let f := fun a : Times => (a.1,a.2.1-a.1,a.2.2)
  let T : Finset Times := range n ×ˢ (range (W+1) ×ˢ range n)
  have hf : Set.MapsTo f ↑(leftNearTimes n W) ↑T := by
    intro a ha
    have h := (mem_filter.mp ha)
    have hh := mem_product.mp h.1
    have ht := mem_product.mp hh.2
    change (a.1,a.2.1-a.1,a.2.2)∈T
    exact mem_product.mpr ⟨hh.1,mem_product.mpr ⟨mem_range.mpr (show a.2.1-a.1<W+1 from Nat.lt_succ_of_le h.2.2),ht.2⟩⟩
  have hi : Set.InjOn f ↑(leftNearTimes n W) := by
    intro a ha b hb h
    have hA := (mem_filter.mp ha).2.1
    have hB := (mem_filter.mp hb).2.1
    change (a.1,a.2.1-a.1,a.2.2)=(b.1,b.2.1-b.1,b.2.2) at h
    obtain ⟨h0,hT⟩ := Prod.mk.inj h
    obtain ⟨h1,h2⟩ := Prod.mk.inj hT
    exact Prod.ext h0 (Prod.ext (by omega) h2)
  have h := card_le_card_of_injOn f hf hi
  simp [T,Nat.mul_assoc] at h ⊢
  exact h

theorem rightNearTimes_card (n W : ℕ) : (rightNearTimes n W).card≤n*n*(W+1) := by
  let f := fun a : Times => (a.1,a.2.1,a.2.2-a.2.1)
  let T : Finset Times := range n ×ˢ (range n ×ˢ range (W+1))
  have hf : Set.MapsTo f ↑(rightNearTimes n W) ↑T := by
    intro a ha
    have h := (mem_filter.mp ha)
    have hh := mem_product.mp h.1
    have ht := mem_product.mp hh.2
    change (a.1,a.2.1,a.2.2-a.2.1)∈T
    exact mem_product.mpr ⟨hh.1,mem_product.mpr ⟨ht.1,mem_range.mpr (show a.2.2-a.2.1<W+1 from Nat.lt_succ_of_le h.2.2)⟩⟩
  have hi : Set.InjOn f ↑(rightNearTimes n W) := by
    intro a ha b hb h
    have hA := (mem_filter.mp ha).2.1
    have hB := (mem_filter.mp hb).2.1
    obtain ⟨h0,hT⟩ := Prod.mk.inj h
    obtain ⟨h1,h2⟩ := Prod.mk.inj hT
    exact Prod.ext h0 (Prod.ext h1 (by omega))
  have h := card_le_card_of_injOn f hf hi
  simp [T,Nat.mul_assoc] at h ⊢
  exact h

theorem sortedNearTimes_card (n W : ℕ) : (sortedNearTimes n W).card≤2*n^2*(W+1) := by
  apply ((card_filter_le _ _).trans (card_union_le _ _)).trans
  have h := Nat.add_le_add (leftNearTimes_card n W) (rightNearTimes_card n W)
  exact h.trans_eq (by ring)

theorem sortedNearTimes_mem_range (n W : ℕ) (u : Times) (hu : u∈sortedNearTimes n W) :
    u.1<n ∧ u.2.1<n ∧ u.2.2<n := by
  have hh : u∈allBirthTimes n := by
    rcases mem_union.mp (mem_filter.mp hu).1 with h|h
    · exact (mem_filter.mp h).1
    · exact (mem_filter.mp h).1
  simpa [allBirthTimes] using hh

variable {X : Type*} [Fintype X]

/-- All prepared close-triple certificates under the true path law.
Any labeling-specific restrictions are handled by only reducing this sum. -/
theorem true_near_time_triples_expectation (K : List X→FiniteLaw X)
    (inc : List X→X→ℕ) (a : ℝ) (ha : 0≤a)
    (h : ∀ hs j, j≤3 → pathMean (K hs) (fun x => ((inc hs x).choose j:ℝ))≤expCoeff a j)
    (n W : ℕ) (hs : List X) :
    pathMean (pathLaw K hs n) (fun q => ∑ u∈sortedNearTimes n W,
      timedChooseProduct inc (tripleMultiplicity u.1 u.2.1 u.2.2) n 0 hs q)≤
        (2*(n:ℝ)^2*(W+1))*a^3 := by
  unfold pathMean
  simp only [mul_sum]
  rw [sum_comm]
  have hStep (u : Times) (hu : u∈sortedNearTimes n W) :
      (∑ q, (pathLaw K hs n).mass q *
        timedChooseProduct inc (tripleMultiplicity u.1 u.2.1 u.2.2) n 0 hs q)≤a^3 := by
    obtain ⟨h1,h2,h3⟩ := sortedNearTimes_mem_range n W u hu
    exact real_triple_time_weight K inc a ha h _ _ _ _ h1 h2 h3 hs
  have hh := sum_le_sum hStep
  rw [sum_const,nsmul_eq_mul] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg ha _))
  exact_mod_cast sortedNearTimes_card n W

#print axioms sortedNearTimes_card
#print axioms true_near_time_triples_expectation
end
end JSP960.CriticalQuery.Predictable
