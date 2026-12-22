module


public import BookPrivateCavitySameMStaticObservedCyclePositive
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

noncomputable def positiveFreshAttach {V : Type*} [DecidableEq V]
    (F : Finset (V×V)) (Old : Finset V) : Finset (V×V) :=
  F.filter (fun e=>e.2∉Old)

theorem positiveAttach_deleted_le (F : Finset (V×V)) (Old : Finset V) (a : V)
    (ha : a∈Old) (hFirst : ∀ e∈F,e.2≠a)
    (hIndeg : ∀ v, (F.filter (fun e=>e.2=v)).card≤2) :
    F.card - (positiveFreshAttach F Old).card ≤ 2*(Old.card-1) := by
  classical
  let R := F.filter (fun e=>e.2∈Old)
  have hCover : R ⊆ (Old.erase a).biUnion (fun v=>F.filter (fun e=>e.2=v)) := by
    intro e he
    have hh := Finset.mem_filter.mp he
    exact Finset.mem_biUnion.mpr ⟨e.2,Finset.mem_erase.mpr ⟨hFirst e hh.1,hh.2⟩,Finset.mem_filter.mpr ⟨hh.1,rfl⟩⟩
  have hB : R.card≤2*(Old.card-1) := calc
    _ ≤ ((Old.erase a).biUnion (fun v=>F.filter (fun e=>e.2=v))).card := Finset.card_le_card hCover
    _ ≤ ∑ v∈Old.erase a,(F.filter (fun e=>e.2=v)).card := Finset.card_biUnion_le
    _ ≤ ∑ _v∈Old.erase a,2 := Finset.sum_le_sum (fun v _=>hIndeg v)
    _ = _ := by simp [Finset.card_erase_of_mem ha, mul_comm]
  have hPart : R.card+(positiveFreshAttach F Old).card=F.card :=
    Finset.card_filter_add_card_filter_not (s:=F) (p:=fun e=>e.2∈Old)
  omega

theorem positiveAttach_union_capacity (E F : Finset (V×V)) (Old : Finset V) (a : V)
    (ha : a∈Old) (hFirst : ∀ e∈F,e.2≠a)
    (hIndeg : ∀ v, (F.filter (fun e=>e.2=v)).card≤2)
    (hE : ∀ e∈E,e.2∈Old) :
    E.card+F.card-2*(Old.card-1) ≤ (E∪positiveFreshAttach F Old).card := by
  have hDis : Disjoint E (positiveFreshAttach F Old) := Finset.disjoint_left.mpr
    (fun e he hF=> (Finset.mem_filter.mp hF).2 (hE e he))
  rw [Finset.card_union_of_disjoint hDis]
  have h := positiveAttach_deleted_le F Old a ha hFirst hIndeg
  omega

theorem positiveAttach_combined_indegree (E F : Finset (V×V)) (Old : Finset V)
    (hE : ∀ e∈E,e.2∈Old)
    (hEd : ∀ v,(E.filter (fun e=>e.2=v)).card≤2)
    (hFd : ∀ v,(F.filter (fun e=>e.2=v)).card≤2) :
    ∀ v,((E∪positiveFreshAttach F Old).filter (fun e=>e.2=v)).card≤2 := by
  classical
  intro v
  by_cases hv : v∈Old
  · refine (Finset.card_le_card ?_).trans (hEd v)
    intro e he
    obtain ⟨hU,heq⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨?_,heq⟩
    rcases Finset.mem_union.mp hU with h|h
    · exact h
    · exact False.elim ((Finset.mem_filter.mp h).2 (heq.symm ▸ hv))
  · refine (Finset.card_le_card ?_).trans (hFd v)
    intro e he
    obtain ⟨hU,heq⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨?_,heq⟩
    rcases Finset.mem_union.mp hU with h|h
    · exact False.elim (hv (heq ▸ hE e h))
    · exact (Finset.mem_filter.mp h).1

noncomputable def combinedAttachRank (Old : Finset V) (R : ℕ) (a b : V→ℕ) (v : V) : ℕ :=
  if v∈Old then a v else R+b v

theorem positiveAttach_preserves_rank (E F : Finset (V×V)) (Old : Finset V)
    (R : ℕ) (a b : V→ℕ)
    (hE : ∀ e∈E,e.1∈Old ∧ e.2∈Old)
    (hA : ∀ e∈E,a e.1<a e.2) (hB : ∀ e∈F,b e.1<b e.2)
    (hOld : ∀ v∈Old,a v<R) :
    ∀ e∈E∪positiveFreshAttach F Old,
      combinedAttachRank Old R a b e.1 < combinedAttachRank Old R a b e.2 := by
  intro e he
  rcases Finset.mem_union.mp he with he|he
  · simpa only [combinedAttachRank,ite_eq_left (hE e he).1,ite_eq_left (hE e he).2] using hA e he
  · have hF := Finset.mem_filter.mp he
    unfold combinedAttachRank
    rw [ite_eq_right hF.2]
    by_cases hOld₁ : e.1∈Old
    · rw [ite_eq_left hOld₁]
      have h := hOld e.1 hOld₁
      omega
    · rw [ite_eq_right hOld₁]
      exact Nat.add_lt_add_left (hB e hF.1) R

end JSP960.BookPrivateCavity.SameM

