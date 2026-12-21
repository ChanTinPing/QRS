module

public import CriticalQueryVisibleCommonOracle
public import CriticalQueryPhysicalCursorDrive
@[expose] public section

/-! Exact state decoding on genuine clipped predecessor histories:
on the true side a successful count report agrees with both the labelled
active-queue size and the number of vertices ever discovered. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample FIFO Poissonization
noncomputable section
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

omit [Fintype V] [Fintype J] [DecidableEq J] in
def readHistory {A Z : Type*} (out : List Z→Z→A) : List Z→List A
  | [] => []
  | z::zs => out zs z::readHistory out zs

omit [Fintype V] [Fintype J] [DecidableEq J] in
theorem readCompatible_defines_visible_history {A Z : Type*} (out : List Z→Z→A)
    (hs : List (A×Z)) (h : readCompatible out hs) :
    hs.map Prod.fst=readHistory out (hs.map Prod.snd) := by
  induction hs with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨hh,he⟩ := h
    simp only [List.map_cons,readHistory,←ih hh,←he]

def stateSize (T : LiveState V) : ℕ×ℕ := ((active T.queue).length,(knownRetained T).card)

omit [Fintype V] in
theorem true_visible_state_after_canonical_step {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W : ℕ) (bin : List V→V→J)
    (hist : List (Arrival (V:=V))) (S : Finset V) (o : Observation V) (F : LiveState V)
    (hT : liveInvariant G S (canonicalHistory G T hist).state)
    (hStep : TrueBFSStep G S (canonicalHistory G T hist).state o F)
    (hW : (observationBirth o).card≤W+2)
    (hState : visibleFIFOState (readHistory (trueVisibleFIFOReadout G T W bin) hist) =
      stateSize (canonicalHistory G T hist).state) :
    visibleFIFOState
      (readHistory (trueVisibleFIFOReadout G T W bin) (fifoArrival o::hist))=stateSize F := by
  let U := (canonicalHistory G T hist).state
  have hKnown := hStep.retained_birth_interface G S hT
  obtain ⟨born,hn,he,hWidth,hu⟩ := hStep.birth_layout G S
  have hCard : (knownRetained F).card=(knownRetained U).card+(observationBirth o).card := by
    rw [hKnown.1,card_union_of_disjoint hKnown.2.1]
  cases hStep with
  | pop x old hX zs hZ hSame =>
    have hH : zs.toFinset⊆hostHits G x U.unseen := by
      rw [hSame]
      exact inter_subset_right
    obtain ⟨a,ha,hNum⟩ := true_visible_pop_count G T W bin hist x old zs.toFinset hX hH hW
    simp only [readHistory,fifoArrival,ha,visibleFIFOState,hNum,hState,stateSize,Prod.mk.injEq]
    constructor
    · have hb : born.length=zs.toFinset.card := by
        rw [←List.toFinset_card_of_nodup hn,he]
        rfl
      rw [hWidth,List.length_append,List.length_tail,hb]
    · exact hCard.symm
  | restart x hE hU hD =>
    have hc : U.queue.current=[] := (List.append_eq_nil_iff.mp hE).1
    have hO : trueVisibleFIFOReadout G T W bin hist (some (.inr x))=none := by
      simp only [trueVisibleFIFOReadout,show (canonicalHistory G T hist).state.queue.current=[] from hc]
    simp only [readHistory,fifoArrival,hO,visibleFIFOState,hState,stateSize,Prod.mk.injEq]
    constructor
    · simp [actualRestart,afterRestart,active]
    · simpa only [observationBirth,card_singleton] using hCard.symm

omit [Fintype V] [Fintype J] [DecidableEq J] in
def historyAfterObs (hist : List (Arrival (V:=V))) : List (Observation V)→List (Arrival (V:=V))
  | [] => hist
  | o::os => historyAfterObs (fifoArrival o::hist) os

omit [Fintype V] in
theorem true_visible_state_after_annotated_run (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W : ℕ) (bin : List V→V→J)
    (hist : List (Arrival (V:=V))) (S : Finset V) (ys : List (Observation V))
    (hT : liveInvariant G S (canonicalHistory G T hist).state)
    (hAnno : AlignedCursor G S (canonicalHistory G T hist) ys)
    (hW : ∀ o∈ys,(observationBirth o).card≤W+2)
    (hState : visibleFIFOState (readHistory (trueVisibleFIFOReadout G T W bin) hist) =
      stateSize (canonicalHistory G T hist).state) :
    visibleFIFOState (readHistory (trueVisibleFIFOReadout G T W bin) (historyAfterObs hist ys)) =
      stateSize (canonicalHistory G T (historyAfterObs hist ys)).state := by
  induction ys generalizing hist with
  | nil => exact hState
  | cons y ys ih =>
    have hh := (hAnno 0 (by simp)).2
    have hStep : TrueBFSStep G S (canonicalHistory G T hist).state y
        (canonicalHistory G T (fifoArrival y::hist)).state := by
      simpa only [List.map_cons,canonicalAt,observedAt,List.getElem?_cons_zero,
        Option.getD_some,canonicalHistory] using hh
    have hTail : AlignedCursor G S (canonicalHistory G T (fifoArrival y::hist)) ys :=
      fun i hi=>hAnno (i+1) (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hi)
    exact ih _ (hStep.invariant G S hT) hTail (fun o ho=>hW o (List.mem_cons_of_mem _ ho))
      (true_visible_state_after_canonical_step T W bin hist S y _ hT hStep (hW y (by simp)) hState)

omit [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] in
theorem historyAfterObs_eq_finalHistory (hs : List (Arrival (V:=V)))
    (n : ℕ) (tr : Path (Arrival (V:=V)) n) (obs : List (Observation V))
    (h : obs.map fifoArrival=pathPayloads n tr) :
    historyAfterObs hs obs=finalHistory n hs tr := by
  induction n generalizing hs obs with
  | zero =>
    cases obs with
    | nil => rfl
    | cons o ys => simp [pathPayloads] at h
  | succ n ih =>
    cases obs with
    | nil => simp [pathPayloads] at h
    | cons o ys =>
      obtain ⟨hO,hR⟩ := List.cons.inj h
      simp only [historyAfterObs,finalHistory,hO]
      exact ih _ _ _ hR

theorem true_visible_state_at_early_path (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (r : ℕ) (hr : r≤P.card) (n : ℕ) (hn : n≤r)
    (W : ℕ) (bin : List V→V→J)
    (tr : Path (Arrival (V:=V)) n)
    (hPos : 0<(canonicalPathLaw G (initCanonical P r hr) n []).mass tr)
    (hClip : ∀ H : Finset V,some (.inl H)∈pathPayloads n tr→H.card≤W+2) :
    let T := initCanonical P r hr
    let hist := finalHistory n [] tr
    visibleFIFOState (readHistory (trueVisibleFIFOReadout G T W bin) hist) =
      stateSize (canonicalHistory G T hist).state := by
  dsimp only
  let T := initCanonical P r hr
  obtain ⟨_,S,hS,obs,hAlign,hAnno,_,_,_⟩ :=
      actual_early_canonical_archived_tape_annotated G P r hr n hn tr hPos
  have hClip' (o : Observation V) (ho : o∈obs) : (observationBirth o).card≤W+2 := by
    cases o with
    | batch B H =>
      apply hClip H
      rw [←hAlign]
      exact List.mem_map.mpr ⟨_,ho,rfl⟩
    | restart x => simp [observationBirth]
  have hInit : liveInvariant G S (canonicalHistory G T []).state :=
    initial_invariant G P S (mem_powersetCard.mp hS).1
  have hDec := true_visible_state_after_annotated_run G T W bin [] S obs hInit hAnno hClip'
    (by simp [readHistory,visibleFIFOState,stateSize,canonicalHistory,T,initCanonical,initialState,
        active,knownRetained,oldActive])
  rwa [historyAfterObs_eq_finalHistory [] n tr obs hAlign] at hDec

#print axioms true_visible_state_at_early_path
end
end JSP960.CriticalQuery.Predictable
