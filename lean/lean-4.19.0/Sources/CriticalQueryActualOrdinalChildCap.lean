module

public import CriticalQueryPhysicalPairGlobal
@[expose] public section

/-! The actual frozen FIFO count trace has at most cap children
at any discovered ordinal. This is a property of the real parent
function, not an externally supplied bound on the reduced stencil. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section

def ordinalChildSet (B : AbstractOrdinalFIFO) (u : ℕ) : Finset ℕ :=
  (range B.known).filter (fun v=>B.parent v=some u)

def ordinalCapInvariant (B : AbstractOrdinalFIFO) (cap : ℕ) : Prop :=
  ordinalInvariant B ∧ B.queue.Pairwise (· < ·) ∧
    (∀ u∈B.queue,ordinalChildSet B u=∅) ∧
    (∀ u,(ordinalChildSet B u).card≤cap)

theorem ordinal_children_new_blocks
    (B : AbstractOrdinalFIFO) (n w : ℕ) (p : Option ℕ) (Q : List ℕ) :
    ordinalChildSet ⟨B.known+n,Q,appendOrdinalParent B.parent B.known n p⟩ w =
      ordinalChildSet B w∪(if p=some w then (List.range' B.known n).toFinset else ∅) := by
  ext x
  simp only [ordinalChildSet,mem_filter,mem_range,mem_union]
  simp only [appendOrdinalParent]
  by_cases h : x<B.known
  · have h' : ¬B.known≤x := by omega
    have h'' : x<B.known+n := by omega
    by_cases hp : p=some w
    · have hx : x∉List.range' B.known n := fun he=>h' (List.mem_range'_1.mp he).1
      simp [h,h',h'',hp,hx]
    · simp [h,h',h'',hp]
  · have hn : B.known≤x := by omega
    by_cases he : x<B.known+n
    · have Hx : x∈List.range' B.known n := List.mem_range'_1.mpr ⟨hn,he⟩
      by_cases hp : p=some w <;> simp [h,hn,he,Hx,hp]
    · have Hx : x∉List.range' B.known n := fun hx=>he (List.mem_range'_1.mp hx).2
      by_cases hp : p=some w <;> simp [h,hn,he,Hx,hp]

theorem no_old_child_at_unborn_ordinal (B : AbstractOrdinalFIFO) (hB : ordinalInvariant B)
    (u : ℕ) (hu : B.known≤u) : ordinalChildSet B u=∅ := by
  ext x
  simp only [notMem_empty,iff_false]
  intro hx
  have H := mem_filter.mp hx
  have hi := mem_range.mp H.1
  have hh := hB.2 _ _ H.2
  omega

theorem ordinal_cap_step {W : ℕ} (B : AbstractOrdinalFIFO) (cap : ℕ)
    (a : IntegerAction W) (hB : ordinalCapInvariant B cap)
    (hCap : ∀ k,a=some k→k.val≤cap) : ordinalCapInvariant (ordinalStep B a) cap := by
  cases a with
  | none =>
    refine ⟨ordinal_step_invariant _ _ hB.1,by simp [ordinalStep],?_,?_⟩
    · intro u hu
      have he : u=B.known := List.mem_singleton.mp hu
      subst u
      change ordinalChildSet ⟨_,_,_⟩ _=∅
      rw [ordinal_children_new_blocks B 1 B.known none [B.known]]
      simp [no_old_child_at_unborn_ordinal B hB.1 B.known le_rfl]
    · intro u
      change (ordinalChildSet ⟨_,_,_⟩ _).card≤_
      rw [ordinal_children_new_blocks B 1 u none [B.known]]
      simpa using hB.2.2.2 u
  | some k =>
    have hk := hCap k rfl
    let Q := B.queue.tail++List.range' B.known k.val
    have hSeen (u : ℕ) (hu : u∈Q) : B.queue.head?≠some u := by
      intro he
      obtain ⟨l,hl⟩ := List.head?_eq_some_iff.mp he
      rcases List.mem_append.mp hu with hT|hN
      · have HT : u∈l := by simpa only [hl,List.tail_cons] using hT
        have HH : (u::l).Pairwise (· < ·) := hl ▸ hB.2.1
        exact (lt_irrefl u ((List.pairwise_cons.mp HH).1 u HT))
      · have hU := hB.1.1 u (by rw [hl]; exact List.mem_cons_self)
        exact (not_le_of_gt hU) (List.mem_range'_1.mp hN).1
    have hc (u : ℕ) :
        ordinalChildSet (ordinalStep B (some k)) u =
          ordinalChildSet B u∪(if B.queue.head?=some u then (List.range' B.known k.val).toFinset else ∅) :=
      ordinal_children_new_blocks B k.val u B.queue.head? Q
    refine ⟨ordinal_step_invariant _ _ hB.1,?_,?_,?_⟩
    · change Q.Pairwise (· < ·)
      rw [List.pairwise_append]
      refine ⟨hB.2.1.tail,List.pairwise_lt_range',?_⟩
      intro u hu v hv
      exact (hB.1.1 u (List.mem_of_mem_tail hu)).trans_le (List.mem_range'_1.mp hv).1
    · intro u hu
      change u∈Q at hu
      rw [hc,ite_eq_right (hSeen u hu),union_empty]
      rcases List.mem_append.mp hu with hT|hN
      · exact hB.2.2.1 u (List.mem_of_mem_tail hT)
      · exact no_old_child_at_unborn_ordinal B hB.1 u (List.mem_range'_1.mp hN).1
    · intro u
      rw [hc]
      by_cases hU : B.queue.head?=some u
      · obtain ⟨l,hl⟩ := List.head?_eq_some_iff.mp hU
        rw [ite_eq_left hU,hB.2.2.1 u (by rw [hl]; exact List.mem_cons_self),empty_union]
        exact (List.toFinset_card_le _).trans (by simpa using hk)
      · simpa [hU] using hB.2.2.2 u

theorem ordinal_cap_of_counts_list {W : ℕ} (cap : ℕ) (h : List (IntegerAction W))
    (hCap : ∀ k,some k∈h→k.val≤cap) : ordinalCapInvariant (ordinalFromCounts h) cap := by
  induction h with
  | nil => simp [ordinalCapInvariant,ordinalFromCounts,ordinalInvariant,ordinalChildSet]
  | cons a h ih =>
    exact ordinal_cap_step _ _ _ (ih (fun k hk=>hCap k (List.mem_cons_of_mem _ hk)))
      (fun k hk=>hCap k (hk ▸ List.mem_cons_self))

#print axioms ordinal_cap_of_counts_list
end
end JSP960.CriticalQuery.FixedSample
