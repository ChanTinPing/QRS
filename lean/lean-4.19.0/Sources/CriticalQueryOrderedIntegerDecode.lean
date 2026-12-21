module

public import CriticalQueryOrderedTruePop
public import CriticalQueryPhysicalOrderedAtom
public import CriticalQueryTrueVisibleDecode
@[expose] public section

/-! Pure integer decoder for the independently ordered scheduler.
Every live tag recovers the physical active width and discovered count;
the actual future ER row has only r-known available child labels. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable FIFO
noncomputable section
variable {V : Type*} [DecidableEq V]

def integerBFSState {W : ℕ} : List (IntegerAction W)→ℕ×ℕ
  | [] => (0,0)
  | none::h => (1,(integerBFSState h).2+1)
  | some k::h =>
    let a := integerBFSState h
    (a.1-1+k.val,a.2+k.val)

def integerBFSPool {W : ℕ} (r : ℕ) (h : List (IntegerAction W)) : Option ℕ :=
  let a := integerBFSState h
  if a.1=0 then none else some (r-a.2)

theorem integer_decoder_one_true_step {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {U F : LiveState V} (hInv : liveInvariant G S U)
    (o : Observation V) (hStep : TrueBFSStep G S U o F)
    {W : ℕ} (h : List (IntegerAction W)) (z : IntegerAction W)
    (hInit : integerBFSState h=stateSize U)
    (hTag : match o with
      | .batch _ H => ∃ a : Fin (W+3),z=some a ∧ a.val=H.card
      | .restart _ => z=none) :
    integerBFSState (z::h)=stateSize F := by
  have hKnown := hStep.retained_birth_interface G S hInv
  obtain ⟨born,hn,he,hWidth,_⟩ := hStep.birth_layout G S
  have hCard : (knownRetained F).card=(knownRetained U).card+(observationBirth o).card := by
    rw [hKnown.1,card_union_of_disjoint hKnown.2.1]
  cases hStep with
  | pop x old hX zs hZ hSame =>
    obtain ⟨a,ha,hA⟩:=hTag
    simp only [ha,integerBFSState,hInit,stateSize,Prod.mk.injEq]
    constructor
    · have hb : born.length=zs.toFinset.card := by
        rw [←List.toFinset_card_of_nodup hn,he]
        rfl
      rw [hWidth,List.length_append,List.length_tail,hb,hA]
    · rw [hA]
      exact hCard.symm
  | restart x hE hU hD =>
    rw [hTag]
    simp only [integerBFSState,hInit,stateSize,Prod.mk.injEq]
    refine ⟨?_,?_⟩
    · simp [actualRestart,afterRestart,active]
    · simpa only [observationBirth,card_singleton] using hCard.symm

theorem actual_ordered_pop_decodes_integer_state {G : SimpleGraph V} [DecidableRel G.Adj]
    (W : ℕ) (T : CanonicalCursor V) (S : Finset V) (x : V) (rest : List V)
    (m : Fin (W+3)) (w : Path (Option V) m.val) (hOld : T.state.queue.current=x::rest)
    (hQ : T.quota=(S∩T.state.unseen).card)
    (hChild : drawnOrderFinset m.val w=children G x T.state.unseen S)
    (hDraw : orderedDrawAdmissible (hostHits G x T.state.unseen) m.val w)
    (hT : liveInvariant G S T.state)
    (h : List (IntegerAction W)) (hI : integerBFSState h=stateSize T.state) :
    integerBFSState (some m::h)=
      stateSize (orderedCanonicalAdvance G W T (orderedChildPayload m w)).state := by
  obtain ⟨hN,hL,_⟩:=ordered_draw_admissible_geometry _ _ _ hDraw
  have hStep := (ordered_canonical_parent_birth_step G W T S x rest m w hOld hQ hChild hN).1
  apply integer_decoder_one_true_step hT _ hStep h (some m) hI
  refine ⟨m,rfl,?_⟩
  rw [drawnOrderFinset_eq_list,List.toFinset_card_of_nodup hN,hL]

#print axioms actual_ordered_pop_decodes_integer_state
end
end JSP960.CriticalQuery.FixedSample

