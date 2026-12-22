module

public import CriticalQueryActualTraceRead
public import CriticalQueryTrueTimestamp
@[expose] public section

/-!
# An actual finite FIFO scheduler using only its observed answers
The retained sample is not stored in the scheduler. Its quota is
updated from answer sizes, and the ordering of newborn labels is
the deterministic finite-set list. This is a concrete policy for
the already proved exact eager/lazy transcript identity.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [DecidableEq V]

structure CanonicalCursor (V : Type*) where
  state : LiveState V
  quota : ℕ
  valid : quota ≤ state.unseen.card

def canonicalArrival (T : CanonicalCursor V) : ArrivalAction V :=
  match T.state.queue.current with
  | [] => if h : T.state.unseen.Nonempty ∧ 0<T.quota then .root T.state.unseen h.1 else .inactive
  | x::_ => .pop x T.state.unseen T.quota T.valid

def canonicalAdvance (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (answer : Arrival (V:=V)) : CanonicalCursor V :=
  match T.state.queue.current, answer with
  | [], some (.inr x) =>
    if h : x∈T.state.unseen ∧ 0<T.quota ∧ T.quota-1≤(T.state.unseen.erase x).card then
      ⟨actualRestart T.state x,T.quota-1,h.2.2⟩ else T
  | x::_, some (.inl H) =>
    if h : H⊆hostHits G x T.state.unseen ∧ H.card≤T.quota ∧
        T.quota-H.card≤(T.state.unseen \ hostHits G x T.state.unseen).card then
      ⟨actualPop G T.state x H.toList,T.quota-H.card,h.2.2⟩ else T
  | _,_ => T

def initCanonical (P : Finset V) (r : ℕ) (hr : r≤P.card) : CanonicalCursor V :=
  ⟨initialState P,r,hr⟩

def canonicalHistory (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) :
    List (Arrival (V:=V))→CanonicalCursor V
  | [] => T
  | x::xs => canonicalAdvance G (canonicalHistory G T xs) x

def canonicalSchedule (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (hs : List (Arrival (V:=V))) : ArrivalAction V :=
  canonicalArrival (canonicalHistory G T hs)

theorem canonical_observed_pop (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (T : CanonicalCursor V) (hQ : T.quota=(S∩T.state.unseen).card)
    (x : V) (old : List V) (hx : T.state.queue.current=x::old) :
    let B := hostHits G x T.state.unseen
    let H := children G x T.state.unseen S
    let T' := canonicalAdvance G T (some (.inl H))
    canonicalArrival T = .pop x T.state.unseen T.quota T.valid ∧
    TrueBFSStep G S T.state (.batch B H) T'.state ∧ T'.quota=(S∩T'.state.unseen).card := by
  dsimp only
  let B := hostHits G x T.state.unseen
  let H := children G x T.state.unseen S
  have hh : T.quota-H.card=(S∩(T.state.unseen \ B)).card := by
    rw [hQ,intersection_quota_batch S T.state.unseen B (filter_subset _ _)]
    rfl
  have hG : H⊆B ∧ H.card≤T.quota ∧ T.quota-H.card≤(T.state.unseen \ B).card := by
    refine ⟨inter_subset_right,?_,?_⟩
    · rw [hQ]
      exact card_le_card (inter_subset_inter Subset.rfl (filter_subset _ _))
    · rw [hh]
      exact card_le_card inter_subset_right
  have hG' : H⊆hostHits G x T.state.unseen ∧ H.card≤T.quota ∧
      T.quota-H.card≤(T.state.unseen \ hostHits G x T.state.unseen).card := hG
  simp only [canonicalArrival,canonicalAdvance,hx,show children G x T.state.unseen S=H from rfl,
    dite_eq_left hG']
  have hp := TrueBFSStep.pop (G:=G) (S:=S) T.state x old hx H.toList H.nodup_toList
    (toList_toFinset H)
  exact ⟨True.intro,by simpa only [toList_toFinset] using hp,hh⟩

theorem canonical_observed_root (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (T : CanonicalCursor V) (hT : liveInvariant G S T.state)
    (hQ : T.quota=(S∩T.state.unseen).card)
    (x : V) (hx : x∈S∩T.state.unseen) (hEmpty : active T.state.queue=[]) :
    let T' := canonicalAdvance G T (some (.inr x))
    (∃ hU, canonicalArrival T = .root T.state.unseen hU) ∧
    TrueBFSStep G S T.state (.restart x) T'.state ∧ T'.quota=(S∩T'.state.unseen).card := by
  dsimp only
  have hCurrent : T.state.queue.current=[] := List.append_eq_nil_iff.mp hEmpty |>.1
  have hu := (mem_inter.mp hx).2
  have hn : T.state.unseen.Nonempty := ⟨x,hu⟩
  have hPos : 0<T.quota := hQ ▸ card_pos.mpr ⟨x,hx⟩
  have he : T.quota-1=(S∩T.state.unseen.erase x).card := by
    rw [hQ,intersection_quota_restart S T.state.unseen x hx]
  have hIf : x∈T.state.unseen ∧ 0<T.quota ∧ T.quota-1≤(T.state.unseen.erase x).card := by
    refine ⟨hu,hPos,?_⟩
    rw [he]
    exact card_le_card inter_subset_right
  have hOn : T.state.unseen.Nonempty ∧ 0<T.quota := ⟨hn,hPos⟩
  simp only [canonicalArrival,canonicalAdvance,hCurrent,dite_eq_left hOn,dite_eq_left hIf]
  exact ⟨⟨hn,True.intro⟩,TrueBFSStep.restart _ _ hEmpty hx
    (fun hD=>disjoint_left.mp hT.2.2.2.2.1 hD hu),he⟩

#print axioms canonical_observed_pop
#print axioms canonical_observed_root
end
end JSP960.CriticalQuery.FixedSample
