module

public import CriticalQueryActualLinearFeedback
public import CriticalQueryAllSignedWindows
public import CriticalQueryOldNoWidth
@[expose] public section

/-! Actual mean of the integer number of children, and its literal
identity with the score of the constant-one potential. Its conditional
MGF uses the fixed-size retained-subset kernel. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable TrueChronology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def actualCursorOffspringMean (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : CanonicalCursor V) : ℝ :=
  match U.state.queue.current with
  | [] => 0
  | x::_=>cursorQ U*(hostHits G x U.state.unseen).card

omit [Fintype V] in
theorem canonical_actual_offspring_innovation (G : SimpleGraph V) [DecidableRel G.Adj]
    {P S : Finset V} {K : ℕ} (C : TrueChronology G P S K) (T : CanonicalCursor V)
    (tr : Path (Arrival (V:=V)) K) (i : Fin K)
    (hC : C.state i.val=(truePathCursor G T K tr i.val).state)
    (hRead : (pathReadAt K [] tr i).2=fifoArrival (C.obs i.val))
    (good : List (Arrival (V:=V))→Prop) [DecidablePred good]
    (hGood : good (pathReadAt K [] tr i).1) :
    C.netOffspring i.val-
      (if i.val∈C.popIndices then actualCursorOffspringMean G (truePathCursor G T K tr i.val)-1 else 0)=
      innovationOnPath (predictableScore G (fun _=>1) (canonicalSchedule G T) good) K [] tr i.val := by
  let t := i.val
  let U := truePathCursor G T K tr t
  let z := (pathReadAt K [] tr i).2
  have hU : U=canonicalHistory G T (pathReadAt K [] tr i).1 := by
    simp only [U,t,truePathCursor,dite_eq_left i.isLt]
  change C.netOffspring t-(if t∈C.popIndices then actualCursorOffspringMean G U-1 else 0)=_
  have hInn :
    innovationOnPath (predictableScore G (fun _=>1) (canonicalSchedule G T) good) K [] tr t=
      canonicalCenteredScore G (fun _=>1) (canonicalArrival U) z := by
    rw [hU]
    simp only [t,innovationOnPath,dite_eq_left i.isLt,predictableScore,ite_eq_left hGood,canonicalSchedule,z]
  rw [hInn]
  have hMode := C.transitions t i.isLt
  generalize hState : C.state t=S0 at hMode hC
  generalize hObs : C.obs t=o at hMode
  generalize hNext : C.state (t+1)=S1 at hMode
  have hUState : S0=U.state := hC
  cases hMode with
  | pop x old hX born hn hBorn =>
    have hCur : U.state.queue.current=x::old := hUState ▸ hX
    have hPop : t∈C.popIndices := by simp [popIndices,hState,active,hX,t,i.isLt]
    have hBirth : C.births t=born.toFinset := by simp [births,hObs,observationBirth]
    have hPayload : z=some (.inl born.toFinset) := by
      simpa only [z,t,hObs,fifoArrival] using hRead
    have hSub : born.toFinset⊆hostHits G x U.state.unseen := by
      rw [hBorn,hUState]
      exact inter_subset_right
    simp only [netOffspring,hPop,ite_true,hBirth,actualCursorOffspringMean,hCur,canonicalArrival,
      canonicalCenteredScore,hPayload,retainedPayload]
    rw [actual_centered_score_as_sets _ _ _ _ _ hSub]
    simp only [sum_const,nsmul_eq_mul,mul_one,cursorQ]
    ring
  | restart x hE hR hD =>
    have hNone : U.state.queue.current=[] := by
      rw [hUState] at hE
      exact List.append_eq_nil_iff.mp hE |>.1
    have hPop : t∉C.popIndices := by simp [popIndices,hState,hE]
    simp only [netOffspring,hPop,ite_false,sub_self,canonicalArrival,hNone]
    split <;> rfl

#print axioms canonical_actual_offspring_innovation
end
end JSP960.CriticalQuery.FixedSample
