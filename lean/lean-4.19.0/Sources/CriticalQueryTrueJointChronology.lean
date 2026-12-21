module

public import CriticalQueryTrueSampleJointLaw
public import CriticalQueryRealCursorRateCaps
@[expose] public section

/-! On a positive *joint* sample/trace atom, the verified actual
chronology has that same sample and the same scheduler cursor at every
position. The last state and the literal birth payloads also agree. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem canonicalAt_last (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (obs : List (Observation V)) :
    canonicalAt G T (obs.map fifoArrival) obs.length=finalCanonical G T obs := by
  induction obs generalizing T with
  | nil => rfl
  | cons o os ih =>
    simpa only [List.map_cons,List.length_cons,canonicalAt,finalCanonical] using
      ih (canonicalAdvance G T (fifoArrival o))

omit [Fintype V] [DecidableEq V] in
theorem pathPayload_at_index (n : ℕ) (hs : List (Arrival (V:=V))) (tr : Path (Arrival (V:=V)) n)
    (i : Fin n) : (pathPayloads n tr)[i.val]?=some (pathReadAt n hs tr i).2 := by
  induction n generalizing hs with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j=>?_) i
    · rfl
    · simpa only [pathPayloads,Fin.val_succ,List.getElem?_cons_succ,pathReadAt,Fin.cases_succ] using
        ih (tr.1::hs) tr.2 j

theorem true_joint_path_chronology (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (r : ℕ) (hr : r≤P.card) (n : ℕ) (hn : n≤r)
    (S : Finset V) (tr : Path (Arrival (V:=V)) n)
    (hJ : 0<(jointSampleCanonical G P r hr n).mass (S,tr)) :
    let T := initCanonical P r hr
    S∈P.powersetCard r ∧
      ∃ C : TrueChronology G P S n,
        C.state n=(canonicalHistory G T (finalHistory n [] tr)).state ∧
        ∀ i : Fin n,let U := canonicalHistory G T (pathReadAt n [] tr i).1
          C.state i.val=U.state ∧ U.quota=(S∩U.state.unseen).card ∧
          (pathReadAt n [] tr i).2=fifoArrival (C.obs i.val) := by
  dsimp only
  let T := initCanonical P r hr
  obtain ⟨hS,obs,hAlign,hTrace,hFeas,hP⟩ := joint_sample_positive_is_eager G P r hr n hn S tr hJ
  have hs := (mem_powersetCard.mp hS).1
  have hQ : T.quota=(S∩T.state.unseen).card := by
    change r=(S∩P).card
    rw [inter_eq_left.mpr hs,(mem_powersetCard.mp hS).2]
  have hA : 0<eagerWeight (fun _=>1) obs (S∩T.state.unseen) := by
    change 0<eagerWeight (fun _=>1) obs (S∩P)
    rwa [inter_eq_left.mpr hs]
  have hAn := (canonical_replay_recorded_annotated G S T obs hTrace
    (initial_invariant G P S hs) hQ hA).2
  have hL : obs.length=n := by rw [←List.length_map fifoArrival,hAlign,pathPayloads_length_at]
  let cursor := canonicalAt G T (obs.map fifoArrival)
  let C : TrueChronology G P S n := {
    state := fun i=>(cursor i).state
    obs := observedAt obs
    initial := by simp [cursor,canonicalAt,T,initCanonical]
    transitions := fun i hi => (hAn i (hL ▸ hi)).2 }
  refine ⟨hS,C,?_,fun i=>?_⟩
  · change (canonicalAt G T (obs.map fifoArrival) n).state=_
    have hLast : canonicalAt G T (obs.map fifoArrival) n=finalCanonical G T obs := by
      simpa only [hL] using canonicalAt_last G T obs
    rw [hLast,final_history_observation_alignment G T n [] tr obs hAlign]
    rfl
  · have he : cursor i.val=canonicalHistory G T (pathReadAt n [] tr i).1 := by
      dsimp only [cursor]
      rw [hAlign]
      exact canonical_cursor_is_path_read G T n [] tr i
    have hq : (cursor i.val).quota=(S∩(cursor i.val).state.unseen).card :=
      (hAn i.val (hL ▸ i.isLt)).1
    refine ⟨congrArg CanonicalCursor.state he,he ▸ hq,?_⟩
    have hRead := pathPayload_at_index n [] tr i
    rw [←hAlign,List.getElem?_map] at hRead
    have hp : i.val<obs.length := hL ▸ i.isLt
    rw [List.getElem?_eq_getElem (h:=hp)] at hRead
    change some (fifoArrival obs[i.val])=some (pathReadAt n [] tr i).2 at hRead
    simpa only [C,observedAt,List.getElem?_eq_getElem (h:=hp),Option.getD_some] using
      (Option.some.inj hRead).symm

#print axioms true_joint_path_chronology
end
end JSP960.CriticalQuery.FixedSample
