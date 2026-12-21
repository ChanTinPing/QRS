module

public import BookPrivateCavitySameMPositivePinSwitch
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

def placeboOpts (N : V→Finset V) (row other pins : Finset V) : Finset V :=
  (row.biUnion N ∪ row ∪ other ∪ pins)ᶜ

theorem placebo_mem (N : V→Finset V) (row other pins : Finset V) (x : V) :
    x∈placeboOpts N row other pins ↔
      (∀ y∈row,x∉N y) ∧ x∉row ∧ x∉other ∧ x∉pins := by
  simp [placeboOpts,Finset.mem_biUnion]

theorem placeboOpts_coverage (N : V→Finset V) (row other pins : Finset V) (d : ℕ)
    (hN : ∀ y∈row,(N y).card≤d) :
    Fintype.card V ≤ (placeboOpts N row other pins).card +
       row.card*d + row.card + other.card + pins.card := by
  have hb : (row.biUnion N).card ≤ row.card*d := by
    apply Finset.card_biUnion_le.trans
    simpa [Nat.mul_comm] using Finset.sum_le_sum hN
  have hc := Finset.card_union_le ((row.biUnion N ∪ row) ∪ other) pins
  have hd := Finset.card_union_le (row.biUnion N ∪ row) other
  have he := Finset.card_union_le (row.biUnion N) row
  have hu := Finset.card_le_univ (row.biUnion N ∪ row ∪ other ∪ pins)
  unfold placeboOpts
  rw [Finset.card_compl]
  omega

omit [Fintype V] in
theorem placebo_two_count (S T : Finset V) (a b : ℕ)
    (ha : a≤S.card) (hb : b+1≤T.card) :
    a*b ≤ ((S ×ˢ T).filter (fun xy => xy.1 ≠ xy.2)).card := by
  have he : ((S ×ˢ T).filter (fun xy => xy.1 ≠ xy.2)) =
      S.biUnion (fun x => ({x} : Finset V) ×ˢ T.erase x) := by
    ext xy
    constructor
    · intro h
      obtain ⟨hm,hn⟩ := Finset.mem_filter.mp h
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hm
      exact Finset.mem_biUnion.mpr ⟨xy.1,h₁,
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,Finset.mem_erase.mpr ⟨Ne.symm hn,h₂⟩⟩⟩
    · intro h
      obtain ⟨x,hx,hm⟩ := Finset.mem_biUnion.mp h
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hm
      have heq : xy.1=x := Finset.mem_singleton.mp h₁
      obtain ⟨hn,ht⟩ := Finset.mem_erase.mp h₂
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨heq.symm ▸ hx,ht⟩,
        fun hh => hn (hh.symm.trans heq)⟩
  rw [he,Finset.card_biUnion]
  · simp only [Finset.card_product,Finset.card_singleton,one_mul]
    calc
      _ ≤ S.card*b := Nat.mul_le_mul_right _ ha
      _ = ∑ _∈S,b := by simp [Nat.mul_comm]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases h : x∈T
        · rw [Finset.card_erase_of_mem h]
          omega
        · rw [Finset.erase_eq_of_not_mem h]
          omega
  · intro x _ y _ hxy
    refine Finset.disjoint_left.mpr fun xy hx hy => hxy ?_
    have h₁ : xy.1=x := by simpa using (Finset.mem_product.mp hx).1
    have h₂ : xy.1=y := by simpa using (Finset.mem_product.mp hy).1
    exact h₁.symm.trans h₂

omit [Fintype V] in
theorem recover_pinned_row (row pins : Finset V) (z : V) (hp : pins⊆row) (hz : z∉row) :
    ((insert z (row \ pins)).erase z)∪pins=row := by
  rw [Finset.erase_insert]
  · exact Finset.sdiff_union_of_subset hp
  · intro h
    exact hz (Finset.mem_sdiff.mp h).1

omit [Fintype V] in
theorem reverse_pinned_placebo_injective (pins target : Finset V) :
    Function.Injective (fun z : target => ((target.erase z.1)∪pins,z.1)) := by
  intro z w h
  exact Subtype.ext (congrArg Prod.snd h)

end JSP960.BookPrivateCavity.SameM
