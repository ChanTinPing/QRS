module

public import CriticalQueryPhysicalOrderedDraw
@[expose] public section

/-! A canonical FIFO cursor with independently ordered actual
children. The unseen pool, parent labels, retained quota, and
physical root/pop action are unchanged; only sibling order differs. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev OrderedBatch (W : ℕ) (V : Type*) := Σ m : Fin (W+3), Path (Option V) m.val

abbrev OrderedArrival (W : ℕ) (V : Type*) := Option (OrderedBatch W V ⊕ V)

def eraseOrderArrival {W : ℕ} : OrderedArrival W V→Arrival (V:=V)
  | none => none
  | some (.inr x) => some (.inr x)
  | some (.inl s) => some (.inl (drawnOrderFinset s.1.val s.2))

def orderedChildPayload {W : ℕ} (m : Fin (W+3)) (w : Path (Option V) m.val) :
    OrderedArrival W V := some (.inl ⟨m,w⟩)

def orderedCanonicalAdvance (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : ℕ) (T : CanonicalCursor V) (z : OrderedArrival W V) : CanonicalCursor V :=
  match T.state.queue.current, z with
  | x::_, some (.inl s) =>
    let H := drawnOrderFinset s.1.val s.2
    if h : H⊆hostHits G x T.state.unseen ∧ H.card≤T.quota ∧
        T.quota-H.card≤(T.state.unseen \ hostHits G x T.state.unseen).card then
      ⟨actualPop G T.state x (drawnOrderList s.1.val s.2),T.quota-H.card,h.2.2⟩
    else T
  | _,_ => canonicalAdvance G T (eraseOrderArrival z)

def orderedCanonicalHistory (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W : ℕ) : List (OrderedArrival W V)→CanonicalCursor V
  | [] => T
  | z::h => orderedCanonicalAdvance G W (orderedCanonicalHistory G T W h) z

def physicalOrderedChildFiber (B : Finset V) {W : ℕ} (m : Fin (W+3))
    (hmB : m.val≤B.card) : FiniteLaw (OrderedArrival W V) := by
  classical
  exact mapLaw (trueUniformOrderedDraw m.val B hmB) (orderedChildPayload m)

theorem erase_physical_ordered_child_fiber (B : Finset V) {W : ℕ} (m : Fin (W+3))
    (hmB : m.val≤B.card) :
    mapLaw (physicalOrderedChildFiber B m hmB) eraseOrderArrival =
      mapLaw (retainedSliceLaw B m.val hmB) (fun H=>some (.inl H)) := by
  classical
  unfold physicalOrderedChildFiber
  rw [map_comp_law,←true_uniform_ordered_draw_push m.val B hmB,map_comp_law]
  rfl

omit [Fintype V] in
theorem ordered_canonical_update_pop (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : ℕ) (T : CanonicalCursor V) (x : V) (rest : List V) (stm : Fin (W+3))
    (w : Path (Option V) stm.val) (hOld : T.state.queue.current=x::rest)
    (hFeas : let H := drawnOrderFinset stm.val w
      H⊆hostHits G x T.state.unseen ∧ H.card≤T.quota ∧
        T.quota-H.card≤(T.state.unseen \ hostHits G x T.state.unseen).card) :
    (orderedCanonicalAdvance G W T (orderedChildPayload stm w)).state =
      actualPop G T.state x (drawnOrderList stm.val w) := by
  dsimp only at hFeas
  simp only [orderedCanonicalAdvance,hOld,orderedChildPayload,dite_eq_left hFeas]

omit [Fintype V] in
theorem ordered_canonical_parent_birth_step (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : ℕ) (T : CanonicalCursor V) (S : Finset V) (x : V) (rest : List V)
    (m : Fin (W+3)) (w : Path (Option V) m.val) (hOld : T.state.queue.current=x::rest)
    (hQ : T.quota=(S∩T.state.unseen).card)
    (hChild : drawnOrderFinset m.val w=children G x T.state.unseen S)
    (hN : (drawnOrderList m.val w).Nodup) :
    let H := drawnOrderFinset m.val w
    let T' := orderedCanonicalAdvance G W T (orderedChildPayload m w)
    TrueBFSStep G S T.state (.batch (hostHits G x T.state.unseen) H) T'.state ∧
      T'.quota=(S∩T'.state.unseen).card := by
  dsimp only
  let B := hostHits G x T.state.unseen
  let H := drawnOrderFinset m.val w
  change H=children G x T.state.unseen S at hChild
  have hQuota : T.quota-H.card=(S∩(T.state.unseen\B)).card := by
    rw [hQ,hChild,intersection_quota_batch S T.state.unseen B (filter_subset _ _)]
    rfl
  have hF : H⊆B ∧ H.card≤T.quota ∧ T.quota-H.card≤(T.state.unseen\B).card := by
    refine ⟨?_,?_,?_⟩
    · rw [hChild]; exact inter_subset_right
    · rw [hQ,hChild]
      exact card_le_card (inter_subset_inter Subset.rfl (filter_subset _ _))
    · rw [hQuota]; exact card_le_card inter_subset_right
  have hF' : drawnOrderFinset m.val w⊆hostHits G x T.state.unseen ∧
      (drawnOrderFinset m.val w).card≤T.quota ∧
      T.quota-(drawnOrderFinset m.val w).card≤(T.state.unseen\hostHits G x T.state.unseen).card := hF
  simp only [orderedCanonicalAdvance,hOld,orderedChildPayload,dite_eq_left hF']
  have hChosen : (drawnOrderList m.val w).toFinset=children G x T.state.unseen S :=
    (drawnOrderFinset_eq_list _ _).symm.trans hChild
  refine ⟨?_,hQuota⟩
  have hp := TrueBFSStep.pop (G:=G) (S:=S) T.state x rest hOld (drawnOrderList m.val w) hN hChosen
  simpa only [←drawnOrderFinset_eq_list] using hp

#print axioms erase_physical_ordered_child_fiber
#print axioms ordered_canonical_parent_birth_step
end
end JSP960.CriticalQuery.FixedSample

