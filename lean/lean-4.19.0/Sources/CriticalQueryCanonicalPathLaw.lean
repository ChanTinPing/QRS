module

public import CriticalQueryCanonicalPositive
@[expose] public section

/-!
# Supported canonical law and its original-slice atom, on live prefixes
For a non-exhausted tape there is no distinction between the finite
path-law definition used by the probability lemmas and the original
eager experiment with a single retained set.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def canonicalPathLaw (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (n : ℕ) (hs : List (Arrival (V:=V))) : FiniteLaw (Path (Arrival (V:=V)) n) :=
  pathLaw (fun h=>arrivalLaw G (canonicalSchedule G T h)) hs n

def pathPayloads : (n : ℕ)→Path (Arrival (V:=V)) n→List (Arrival (V:=V))
  | 0,_ => []
  | n+1,tr => tr.1::pathPayloads n tr.2

def readyOnTape (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) :
    (n : ℕ)→List (Arrival (V:=V))→Path (Arrival (V:=V)) n→Prop
  | 0,_,_ => True
  | n+1,hs,tr => canonicalSchedule G T hs≠.inactive ∧ readyOnTape G T n (tr.1::hs) tr.2

theorem canonical_positive_trace (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (n : ℕ) (hs : List (Arrival (V:=V))) (tr : Path (Arrival (V:=V)) n)
    (hAct : readyOnTape G T n hs tr) (hPos : 0<(canonicalPathLaw G T n hs).mass tr) :
    ∃ obs : List (Observation V), obs.map fifoArrival=pathPayloads n tr ∧
      canonicalTrace G (canonicalHistory G T hs) obs ∧
      feasible (canonicalHistory G T hs).state.unseen (canonicalHistory G T hs).quota obs ∧
      (canonicalPathLaw G T n hs).mass tr=
        scheduledAtom G (fun _=>1) (canonicalHistory G T hs) obs := by
  induction n generalizing hs with
  | zero =>
    refine ⟨[],rfl,trivial,?_,?_⟩
    · simpa only [feasible] using (canonicalHistory G T hs).valid
    · simp only [canonicalPathLaw,pathLaw,nilLaw,scheduledAtom,
        sliceMean_one _ _ (canonicalHistory G T hs).valid]
  | succ n ih =>
    let U := canonicalHistory G T hs
    let k := fun h=>arrivalLaw G (canonicalSchedule G T h)
    let p := k hs
    let Q := canonicalPathLaw G T n (tr.1::hs)
    have hp : 0<p.mass tr.1 := by
      have h := pos_of_mul_pos_left (show 0<p.mass tr.1*Q.mass tr.2 from hPos) (Q.nonneg _)
      exact h
    have hq : 0<Q.mass tr.2 :=
      pos_of_mul_pos_right (show 0<p.mass tr.1*Q.mass tr.2 from hPos) (p.nonneg _)
    have ha : canonicalArrival U≠.inactive := hAct.1
    obtain ⟨o,ho,hMode,hStep⟩ := canonical_positive_active_step G U tr.1 ha hp
    obtain ⟨ys,hObs,hTrace,hFeas,hAt⟩ := ih (tr.1::hs) tr.2 hAct.2 hq
    have hNext : canonicalHistory G T (tr.1::hs)=canonicalAdvance G U (fifoArrival o) := by
      rw [ho]
      rfl
    refine ⟨o::ys,?_,?_,hStep ys hFeas,?_⟩
    · simp [pathPayloads,ho,hObs]
    · exact ⟨hMode,hNext ▸ hTrace⟩
    · change p.mass tr.1 * Q.mass tr.2 =
        p.mass (fifoArrival o)*scheduledAtom G (fun _=>1) (canonicalAdvance G U (fifoArrival o)) ys
      rw [ho]
      exact congrArg (p.mass tr.1 * ·) hAt

theorem canonical_positive_initial_path_atom (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (r : ℕ) (hr : r≤P.card) (n : ℕ) (tr : Path (Arrival (V:=V)) n)
    (hAct : readyOnTape G (initCanonical P r hr) n [] tr)
    (hPos : 0<(canonicalPathLaw G (initCanonical P r hr) n []).mass tr) :
    ∃ obs : List (Observation V),obs.map fifoArrival=pathPayloads n tr ∧
      canonicalTrace G (initCanonical P r hr) obs ∧ feasible P r obs ∧
      (canonicalPathLaw G (initCanonical P r hr) n []).mass tr=
        sliceMean P r (eagerWeight (fun _=>1) obs) := by
  obtain ⟨obs,hObs,hTrace,hFeas,hAt⟩ := canonical_positive_trace G (initCanonical P r hr)
    n [] tr hAct hPos
  exact ⟨obs,hObs,hTrace,hFeas,hAt.trans (canonical_matches_eager G _ _ obs hTrace hFeas)⟩

#print axioms canonical_positive_initial_path_atom
end
end JSP960.CriticalQuery.FixedSample
