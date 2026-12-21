module

public import RemovalTerminalLawEarlyTrackingBFLParents
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants

theorem nextSelected_after (C : Finset ℕ) (a z : ℕ) (hz : z∈C) (ha : a<z) :
    ∃ b, b∈C ∧ a<b ∧ b≤z ∧ ∀ i, a < i → i < b → i∉C := by
  let S := C.filter (fun i => a < i)
  have hzm : z∈S := Finset.mem_filter.mpr ⟨hz,ha⟩
  let b := S.min' ⟨z,hzm⟩
  have hb : b∈S := Finset.min'_mem S _
  refine ⟨b,(Finset.mem_filter.mp hb).1,(Finset.mem_filter.mp hb).2,Finset.min'_le S _ hzm,?_⟩
  intro i hi hib hmem
  have hmi : i∈S := Finset.mem_filter.mpr ⟨hmem,hi⟩
  exact (Nat.not_lt_of_ge (Finset.min'_le S i hmi)) hib

theorem bfl_single_gap_lower_labels (C : Finset ℕ) (a b : ℕ)
    (hpre : ∀ i<a,i∈C) :
    ∀ v∈Finset.Ico a b, ∀ x<v, x∈C∪Finset.Ico a b := by
  intro v hv x hx
  have hv' := Finset.mem_Ico.mp hv
  by_cases h : x<a
  · exact Finset.mem_union_left _ (hpre x h)
  · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)

theorem bfl_double_gap_lower_labels (C : Finset ℕ) (a b d : ℕ)
    (hb : b∈C) (hpre : ∀ i<a,i∈C) :
    let F := Finset.Ico a b ∪ Finset.Ico (b+1) d;
    ∀ v∈F, ∀ x<v, x∈C∪F := by
  let F := Finset.Ico a b ∪ Finset.Ico (b+1) d
  change ∀ v∈F, ∀ x<v, x∈C∪F
  intro v hv x hx
  by_cases hxa : x<a
  · exact Finset.mem_union_left _ (hpre x hxa)
  by_cases hxb : x<b
  · exact Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_Ico.mpr ⟨by omega,hxb⟩))
  by_cases hxb' : x=b
  · exact Finset.mem_union_left _ (hxb' ▸ hb)
  have hvd : v<d := by
    rcases Finset.mem_union.mp hv with h|h
    · have h' := Finset.mem_Ico.mp h
      omega
    · exact (Finset.mem_Ico.mp h).2
  exact Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_Ico.mpr ⟨by omega,by omega⟩))

theorem bfl_single_gap_disjoint (C : Finset ℕ) (a b : ℕ)
    (ha : a∉C) (hb : ∀ i,a < i → i < b → i∉C) : Disjoint C (Finset.Ico a b) := by
  rw [Finset.disjoint_left]
  intro i hci hi
  have h := Finset.mem_Ico.mp hi
  by_cases he : i=a
  · exact ha (he ▸ hci)
  · exact hb i (by omega) h.2 hci

theorem bfl_double_gap_disjoint (C : Finset ℕ) (a b d : ℕ)
    (ha : a∉C) (hb : ∀ i,a < i → i < b → i∉C)
    (hc : b+1∉C) (hd : ∀ i,b + 1 < i → i < d → i∉C) :
    Disjoint C (Finset.Ico a b ∪ Finset.Ico (b+1) d) :=
  Finset.disjoint_union_right.mpr ⟨bfl_single_gap_disjoint C a b ha hb,
    bfl_single_gap_disjoint C (b+1) d hc hd⟩

end JSP960.RemovalTerminalLaw
