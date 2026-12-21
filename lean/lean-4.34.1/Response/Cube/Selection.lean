module

public import Response.Cube.Process
public import Mathlib.Tactic.Linarith
@[expose] public section

namespace Response.Cube
open Finset
variable {α ι : Type} [DecidableEq α] [Fintype ι]

/-- The index records both row openings and positive labels.
Distinct indices may have identical supports. -/
def charge (A : ι → Finset α) (i : α) := (univ.filter fun a => i ∈ A a).card

theorem total_charge (A : ι → Finset α) (I : Finset α) (hA : ∀ a, (A a).card ≤ 3) :
    ∑ i ∈ I, charge A i ≤ Fintype.card ι * 3 := by
  simp only [charge,card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : ι, 3 := by
      apply sum_le_sum
      intro a _
      rw [← card_filter]
      exact (card_le_card (show I.filter (fun i => i ∈ A a) ⊆ A a from
        fun i hi => (mem_filter.mp hi).2)).trans (hA a)
    _ = _ := by simp

def hot (A : ι → Finset α) (I : Finset α) (H : ℕ) := I.filter fun i => H < charge A i

theorem hot_bound (A : ι → Finset α) (I : Finset α) (H : ℕ) (hA : ∀ a, (A a).card ≤ 3) :
    (hot A I H).card * (H+1) ≤ Fintype.card ι * 3 := by
  calc
    _ = ∑ _ ∈ hot A I H, (H+1) := by simp
    _ ≤ ∑ i ∈ hot A I H, charge A i := sum_le_sum fun i hi => Nat.succ_le_of_lt (mem_filter.mp hi).2
    _ ≤ _ := total_charge A _ hA

theorem polluted_bound (A : ι → Finset α) (hA : ∀ a, (A a).card ≤ 3) :
    (univ.biUnion fun a => (A a).powersetCard 2).card ≤ Fintype.card ι * 3 := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ : ι, 3 := by
      apply sum_le_sum
      intro a _
      rw [card_powersetCard]
      exact Nat.choose_le_choose 2 (hA a)
    _ = _ := by simp

theorem clean_pair (A : ι → Finset α) (I : Finset α) (H : ℕ)
    (used : Finset (Finset α)) (hA : ∀ a, (A a).card ≤ 3)
    (hbudget : used.card + Fintype.card ι * 3 +
      (Fintype.card ι * 3 / (H+1)) * I.card < I.card.choose 2) :
    ∃ p ∈ I.powersetCard 2, p ∉ used ∧ (∀ i ∈ p, charge A i ≤ H) ∧
      ∀ a, ¬ p ⊆ A a := by
  let P := univ.biUnion fun a => (A a).powersetCard 2
  let Q := (hot A I H).biUnion fun i => I.image (fun j => ({i,j} : Finset α))
  have q : Q.card ≤ (Fintype.card ι * 3 / (H+1)) * I.card := by
    have hot_le := (Nat.le_div_iff_mul_le (Nat.succ_pos H)).mpr (hot_bound A I H hA)
    unfold Q
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _ ∈ hot A I H, I.card := sum_le_sum fun _ _ => card_image_le
      _ ≤ _ := by simpa using Nat.mul_le_mul_right I.card hot_le
  have b : (used ∪ P ∪ Q).card < (I.powersetCard 2).card := by
    rw [card_powersetCard]
    exact lt_of_le_of_lt ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left (polluted_bound A hA) _)) q))
      hbudget
  obtain ⟨p,hp,hh⟩ := exists_mem_notMem_of_card_lt_card b
  simp only [mem_union,not_or] at hh
  obtain ⟨sub,h2⟩ := mem_powersetCard.mp hp
  refine ⟨p,hp,hh.1.1,?_,?_⟩
  · intro i hi
    by_contra! he
    apply hh.2
    refine mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨sub hi,he⟩,?_⟩
    obtain ⟨u,v,_,rfl⟩ := card_eq_two.mp h2
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact mem_image.mpr ⟨v,sub (by simp),rfl⟩
    · exact mem_image.mpr ⟨u,sub (by simp),by simp [pair_comm]⟩
  · intro a ha
    exact hh.1.2 (mem_biUnion.mpr ⟨a,mem_univ _,mem_powersetCard.mpr ⟨ha,h2⟩⟩)

end Response.Cube
