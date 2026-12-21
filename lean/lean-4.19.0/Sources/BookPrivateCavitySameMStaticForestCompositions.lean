module

public import BookPrivateCavitySameMStaticForestMass
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

def lengthCompositions : ℕ→ℕ→Finset (List ℕ)
  | 0,L => if L=0 then {[]} else ∅
  | m+1,L => (Finset.range (L+1)).biUnion (fun k=>(lengthCompositions m (L-k)).image (List.cons k))

theorem mem_lengthCompositions (m L : ℕ) (ks : List ℕ) :
    ks∈lengthCompositions m L ↔ ks.length=m ∧ ks.sum=L := by
  induction m generalizing L ks with
  | zero =>
    cases ks with
    | nil => by_cases h : L=0 <;> simp [lengthCompositions,h,eq_comm]
    | cons k ks => by_cases h : L=0 <;> simp [lengthCompositions,h]
  | succ m ih =>
    constructor
    · intro h
      obtain ⟨k,hk,hm⟩ := Finset.mem_biUnion.mp h
      obtain ⟨ls,hl,rfl⟩ := Finset.mem_image.mp hm
      have hh := (ih (L-k) ls).mp hl
      have hLin := (Finset.mem_range.mp hk)
      simp only [List.length_cons,List.sum_cons,hh.1,hh.2,true_and]
      omega
    · rintro ⟨hL,hSum⟩
      cases ks with
      | nil => simp at hL
      | cons k ks =>
        simp only [List.length_cons,List.sum_cons] at hL hSum
        have hl : ks.length=m := by omega
        have hs : ks.sum=L-k := by omega
        have hk : k∈Finset.range (L+1) := Finset.mem_range.mpr (by omega)
        exact Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_image.mpr ⟨ks,(ih _ _).mpr ⟨hl,hs⟩,rfl⟩⟩

theorem lengthCompositions_card_le (m L : ℕ) :
    (lengthCompositions m L).card ≤ (L+1)^m := by
  induction m generalizing L with
  | zero =>
    by_cases h : L=0 <;> simp [lengthCompositions,h]
  | succ m ih =>
    simp only [lengthCompositions]
    calc
      _ ≤ ∑ k∈Finset.range (L+1),((lengthCompositions m (L-k)).image (List.cons k)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _k∈Finset.range (L+1),(L+1)^m := by
        apply Finset.sum_le_sum
        intro k _
        exact Finset.card_image_le.trans ((ih (L-k)).trans
          (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.sub_le _ _) 1) _))
      _ = _ := by simp [nsmul_eq_mul,pow_succ,Nat.mul_comm]

end JSP960.BookPrivateCavity.SameM
