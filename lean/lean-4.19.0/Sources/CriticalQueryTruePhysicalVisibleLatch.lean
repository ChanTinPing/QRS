module

public import CriticalQueryTruePathGuard
@[expose] public section

/-! The reference latch remains on for every true good-width prefix.
It is a function of only the coarse reports, not of host labels. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FIFO FixedSample TrueChronology Reference
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def criticalWidthGate (W K r : ℕ) (s : ℕ×ℕ) : Prop :=
  s.1≤W ∧ s.2-s.1<r ∧ s.2-s.1≤K

theorem criticalWidthGate_matches_reference (W K r : ℕ) (s : ℕ×ℕ)
    (h : criticalWidthGate W K r s) : s.1≤W ∧ s.2-s.1<r ∧ s.2-s.1≤K := h

omit [Fintype V] in
theorem actual_visible_latch_active_on_width
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (r : ℕ) (hr : r≤P.card)
    (K : ℕ) (hK : K<r) (tr : Path (Arrival (V:=V)) K)
    {S : Finset V} (C : TrueChronology G P S K) (hS : S⊆P)
    (W : ℕ) (bin : List V→V→I)
    (hCursor : ∀ i : Fin K,C.state i.val=(truePathCursor G (initCanonical P r hr) K tr i.val).state)
    (hRead : ∀ i : Fin K,(pathReadAt K [] tr i).2=fifoArrival (C.obs i.val))
    (hWidth : ∀ i≤K,(active (C.state i).queue).length≤W) :
    ∀ i : Fin K,criticalWidthGate W K r
      (referenceLatchedCoordinates (criticalWidthGate W K r)
        (readHistory (trueVisibleFIFOReadout G (initCanonical P r hr) W bin)
          (pathReadAt K [] tr i).1)) := by
  let T := initCanonical P r hr
  let out := trueVisibleFIFOReadout G T W bin
  let g := criticalWidthGate W K r
  have hGateTrue (t : ℕ) (ht : t≤K) : g (stateSize (C.state t)) := by
    change (active (C.state t).queue).length≤W ∧
      (knownRetained (C.state t)).card-(active (C.state t).queue).length<r ∧
      (knownRetained (C.state t)).card-(active (C.state t).queue).length≤K
    have ht0 := (C.processed_card t ht).trans ht
    have hCard : (knownRetained (C.state t)).card-
        (active (C.state t).queue).length=(C.state t).processed.card := by
      unfold knownRetained
      rw [card_union_of_disjoint (C.invariant hS t ht).2.2.2.1.symm]
      unfold oldActive
      rw [List.toFinset_card_of_nodup (C.invariant hS t ht).1,Nat.add_sub_cancel]
    rw [hCard]
    exact ⟨hWidth t ht,ht0.trans_lt hK,ht0⟩
  have hDec := actual_visible_state_under_path_width G P r hr K tr C hS W bin hCursor hRead hWidth
  have he (t : ℕ) (ht : t≤K) :
      referenceLatchedCoordinates g (readHistory out (finalHistory t [] (takeTape K t ht tr))) = stateSize (C.state t) := by
    induction t with
    | zero =>
      simp [out,finalHistory,readHistory,referenceLatchedCoordinates,C.initial,stateSize,initialState,active,knownRetained,oldActive]
    | succ t ih =>
      let i : Fin K := ⟨t,ht⟩
      have hi := i.isLt.le
      have hprev := ih hi
      have hDec' := hDec t hi
      rw [history_prefix_eq_preread K [] tr i] at hprev hDec'
      change visibleFIFOState (readHistory out (pathReadAt K [] tr i).1)=_ at hDec'
      have hA : g (referenceLatchedCoordinates g (readHistory out (pathReadAt K [] tr i).1)) := by
        rw [hprev]
        exact hGateTrue t hi
      have hn := hDec (t+1) ht
      rw [history_prefix_succ K [] tr i] at hn ⊢
      change visibleFIFOState (readHistory out ((pathReadAt K [] tr i).2::(pathReadAt K [] tr i).1))=_ at hn
      rw [←hn]
      simp only [readHistory]
      cases hO : out (pathReadAt K [] tr i).1 (pathReadAt K [] tr i).2 <;>
        simp only [referenceLatchedCoordinates,ite_eq_left hA,hprev,visibleFIFOState,hDec']
  intro i
  have hi := he i.val i.isLt.le
  rw [history_prefix_eq_preread K [] tr i] at hi
  change g (referenceLatchedCoordinates g (readHistory out (pathReadAt K [] tr i).1))
  rw [hi]
  exact hGateTrue i.val i.isLt.le

#print axioms actual_visible_latch_active_on_width
end
end JSP960.CriticalQuery.Predictable
