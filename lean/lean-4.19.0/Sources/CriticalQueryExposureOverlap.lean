module

public import CriticalQueryFixedSampleAllBins
public import Mathlib.Data.Nat.Choose.Basic
@[expose] public section

/-!
# Real FIFO exposure depletion: pair, triple and forced-root accounting
No randomness enters these identities. They separate the literal hidden
membership universe from a sum of raw pair codegrees. A closed book must
bound the site-wise triple overcount, not merely a generic degree cap.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
variable {V : Type*} [DecidableEq V]

def neighborUnion (G : SimpleGraph V) [DecidableRel G.Adj] (P D : Finset V) : Finset V :=
  D.biUnion (fun y => hostHits G y P)

def actualUnseen (G : SimpleGraph V) [DecidableRel G.Adj] (P D R : Finset V) : Finset V :=
  P \ (R ∪ neighborUnion G P D)

theorem unseen_after_full_batch (G : SimpleGraph V) [DecidableRel G.Adj]
    (P D R : Finset V) (x : V) :
    actualUnseen G P D R \ hostHits G x (actualUnseen G P D R) =
      actualUnseen G P (insert x D) R := by
  ext y
  simp only [actualUnseen,neighborUnion,biUnion_insert,hostHits,mem_sdiff,mem_union,mem_filter]
  tauto

theorem unseen_after_forced_root (G : SimpleGraph V) [DecidableRel G.Adj]
    (P D R : Finset V) (x : V) :
    (actualUnseen G P D R).erase x = actualUnseen G P D (insert x R) := by
  ext y
  simp only [actualUnseen,mem_erase,mem_sdiff,mem_union,mem_insert]
  tauto

private theorem first_collision_choose (m : ℕ) : m - 1 ≤ m.choose 2 := by
  cases m with
  | zero => simp
  | succ n => simp [Nat.choose_succ_succ, Nat.choose_one_right]

/-- Raw pair incidence minus covered-site count is nonnegative, and each
overcount is paid by one pair of already exposed neighbors at that site. -/
theorem pair_overcount_le_triples (G : SimpleGraph V) [DecidableRel G.Adj]
    (P D C : Finset V) (hCP : C ⊆ P) :
    let used := (C ∩ neighborUnion G P D).card
    let raw := ∑ z ∈ C, (hostHits G z D).card
    used ≤ raw ∧ raw-used ≤ ∑ z ∈ C, ((hostHits G z D).card.choose 2) := by
  classical
  let used := (C ∩ neighborUnion G P D).card
  let raw := ∑ z ∈ C, (hostHits G z D).card
  let A := fun z : V => if 0 < (hostHits G z D).card then 1 else 0
  have he : used = ∑ z ∈ C, A z := by
    have hX : C ∩ neighborUnion G P D =
        C.filter (fun z => 0 < (hostHits G z D).card) := by
      ext z
      constructor
      · intro hz
        obtain ⟨hzC,hzU⟩ := mem_inter.mp hz
        obtain ⟨y,hyD,hzy⟩ := mem_biUnion.mp hzU
        exact mem_filter.mpr ⟨hzC,card_pos.mpr ⟨y,
          mem_filter.mpr ⟨hyD,(mem_filter.mp hzy).2.symm⟩⟩⟩
      · intro hz
        obtain ⟨hzC,hzD⟩ := mem_filter.mp hz
        obtain ⟨y,hy⟩ := card_pos.mp hzD
        obtain ⟨hyD,hzy⟩ := mem_filter.mp hy
        exact mem_inter.mpr ⟨hzC,mem_biUnion.mpr ⟨y,hyD,
          mem_filter.mpr ⟨hCP hzC,hzy.symm⟩⟩⟩
    change (C ∩ neighborUnion G P D).card = _
    rw [hX,card_filter]
  have hle (z : V) : A z ≤ (hostHits G z D).card := by
    by_cases h : 0 < (hostHits G z D).card
    · simp only [A,ite_eq_left h]; exact h
    · simp only [A,ite_eq_right h]; exact Nat.zero_le _
  have htri (z : V) : (hostHits G z D).card ≤
      A z + ((hostHits G z D).card.choose 2) := by
    let k := (hostHits G z D).card
    change k ≤ (if 0<k then 1 else 0) + k.choose 2
    by_cases h : 0 < k
    · simp only [h,ite_true]
      have hh := first_collision_choose k
      omega
    · have : k = 0 := by omega
      simp [this]
  have hA : used ≤ raw := by
    rw [he]
    exact sum_le_sum (fun z _ => hle z)
  have hB : raw ≤ used + ∑ z ∈ C, ((hostHits G z D).card.choose 2) := by
    rw [he,← sum_add_distrib]
    exact sum_le_sum (fun z _ => htri z)
  exact ⟨hA,by omega⟩

/-- Exact fresh sample row degree in terms of raw pair-codegree depletion,
including the correction for forced roots that were not neighbor queries. -/
theorem exact_fresh_depletion (G : SimpleGraph V) [DecidableRel G.Adj]
    (P D R : Finset V) (x : V) :
    let C := hostHits G x P
    let used := (C ∩ neighborUnion G P D).card
    let raw := ∑ y ∈ D, (hostHits G y C).card
    let rootOnly := ((C ∩ R) \ neighborUnion G P D).card
    let fresh := (hostHits G x (actualUnseen G P D R)).card
    fresh + raw + rootOnly = C.card + (raw-used) := by
  classical
  let C := hostHits G x P
  let A := neighborUnion G P D
  have hsplit : (hostHits G x (actualUnseen G P D R)).card + (C ∩ A).card +
      ((C ∩ R) \ A).card = C.card := by
    have hF : hostHits G x (actualUnseen G P D R) = (C \ A) \ R := by
      ext z
      simp only [C,A,hostHits,actualUnseen,mem_filter,mem_sdiff,mem_union]
      tauto
    have hRA : (C ∩ R) \ A = (C \ A) ∩ R := by
      ext z
      simp only [mem_sdiff,mem_inter]
      tauto
    rw [hF,hRA]
    have hC := card_sdiff_add_card_inter C A
    have hD := card_sdiff_add_card_inter (C \ A) R
    omega
  dsimp only
  rw [← twoStep_incidence G C D]
  have hu := (pair_overcount_le_triples G P D C (filter_subset _ _)).1
  change (C ∩ A).card ≤ ∑ z ∈ C, (hostHits G z D).card at hu
  change (hostHits G x (actualUnseen G P D R)).card + (∑ z ∈ C, (hostHits G z D).card) +
      ((C ∩ R) \ A).card = C.card + ((∑ z ∈ C, (hostHits G z D).card)-(C ∩ A).card)
  omega

#print axioms unseen_after_full_batch
#print axioms pair_overcount_le_triples
#print axioms exact_fresh_depletion
end JSP960.CriticalQuery.FixedSample

