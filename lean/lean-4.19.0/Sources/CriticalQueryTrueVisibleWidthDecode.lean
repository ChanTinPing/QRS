module

public import CriticalQueryTrueSmoothMeanEnergy
public import CriticalQueryAllSignedWindows
@[expose] public section

/-! At every point of a true width-controlled canonical trace, the
label-free counts really decode the current cursor. No reverse decoder
for host labels is used. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FIFO FixedSample TrueChronology
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] in
theorem history_prefix_eq_preread {Z : Type*} (n : ℕ) (hs : List Z) (tr : Path Z n)
    (i : Fin n) : finalHistory i.val hs (takeTape n i.val i.isLt.le tr)=(pathReadAt n hs tr i).1 := by
  induction n generalizing hs with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j=>?_) i
    · rfl
    · simpa only [takeTape,finalHistory,pathReadAt,Fin.cases_succ,Fin.val_succ] using ih (tr.1::hs) tr.2 j

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] in
theorem history_prefix_succ {Z : Type*} (n : ℕ) (hs : List Z) (tr : Path Z n)
    (i : Fin n) : finalHistory (i.val+1) hs (takeTape n (i.val+1) i.isLt tr)=
      (pathReadAt n hs tr i).2::(pathReadAt n hs tr i).1 := by
  induction n generalizing hs with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j=>?_) i
    · rfl
    · simpa only [takeTape,finalHistory,pathReadAt,Fin.cases_succ,Fin.val_succ] using ih (tr.1::hs) tr.2 j

omit [Fintype V] in
theorem actual_visible_state_under_path_width
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (r : ℕ) (hr : r≤P.card)
    (K : ℕ) (tr : Path (Arrival (V:=V)) K) {S : Finset V} (C : TrueChronology G P S K) (hS : S⊆P)
    (W : ℕ) (bin : List V→V→I)
    (hCursor : ∀ i : Fin K,C.state i.val=(truePathCursor G (initCanonical P r hr) K tr i.val).state)
    (hRead : ∀ i : Fin K,(pathReadAt K [] tr i).2=fifoArrival (C.obs i.val))
    (hWidth : ∀ i≤K,(active (C.state i).queue).length≤W) :
    ∀ t,∀ ht : t≤K,
      visibleFIFOState (readHistory (trueVisibleFIFOReadout G (initCanonical P r hr) W bin)
        (finalHistory t [] (takeTape K t ht tr)))=stateSize (C.state t) := by
  let T := initCanonical P r hr
  intro t
  induction t with
  | zero =>
    intro ht
    simp [C.initial,stateSize,knownRetained,oldActive,initialState,active,finalHistory,readHistory,visibleFIFOState]
  | succ t ih =>
    intro ht
    let i : Fin K := ⟨t,ht⟩
    have hs := hCursor i
    rw [truePathCursor,dite_eq_left i.isLt] at hs
    have hStep := C.transitions t i.isLt
    have hInv := C.invariant hS t i.isLt.le
    rw [hs] at hStep hInv
    have hDec := ih i.isLt.le
    rw [history_prefix_eq_preread K [] tr i,hs] at hDec
    have hW : (observationBirth (C.obs t)).card≤W+2 := by
      obtain ⟨born,hn,hb,ha,_⟩ := hStep.birth_layout G S
      have hw := hWidth (t+1) ht
      rw [ha,List.length_append] at hw
      rw [←hb,List.toFinset_card_of_nodup hn]
      omega
    have h := true_visible_state_after_canonical_step T W bin (pathReadAt K [] tr i).1 S (C.obs t)
      (C.state (t+1)) hInv hStep hW hDec
    rw [history_prefix_succ K [] tr i,hRead i]
    exact h

#print axioms actual_visible_state_under_path_width
end
end JSP960.CriticalQuery.Predictable
