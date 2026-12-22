module

public import CriticalQueryActualCanonicalRareTail
public import CriticalQueryAllSignedWindows
public import CriticalQueryNominalOldColumn
@[expose] public section

/-! The long signed processed-column statistic is driven by exactly the
same actual predictable innovations as the short live cohort windows.
A restart contributes zero to this innovation, not a dropped sample. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable TrueChronology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_full_tally_cost_via_canonical_innovations
    (G : SimpleGraph V) [DecidableRel G.Adj] {P S : Finset V} {K : ℕ}
    (C : TrueChronology G P S K) (T : CanonicalCursor V) (tr : Path (Arrival (V:=V)) K)
    (hPos : 0<(canonicalPathLaw G T K []).mass tr) (x0 : V)
    (hCursor : ∀ i : Fin K, C.state i.val=(truePathCursor G T K tr i.val).state)
    (hRead : ∀ i : Fin K,(pathReadAt K [] tr i).2=fifoArrival (C.obs i.val))
    (good : List (Arrival (V:=V))→Prop) [DecidablePred good]
    (hGood : ∀ i : Fin K,good (pathReadAt K [] tr i).1)
    (f : V→ℝ) (p : ℝ) (s n : ℕ) (hn : n≤K)
    (b d E : ℝ) (hb : ∀ x,|finitePotential G p f s x|≤b)
    (hd : 0≤d)
    (hDrift : ∀ i : Fin K,signedCursorDrift G (truePathCursor G T K tr i.val) p b≤d)
    (hStat : |intervalScalar (innovationOnPath
      (predictableScore G (finitePotential G p f s) (canonicalSchedule G T) good) K [] tr) 0 n|≤E) :
    |∑ i∈range n,C.tallyPotentialError x0 p f s i|≤ E+(n:ℝ)*d := by
  let g := finitePotential G p f s
  let I := innovationOnPath (predictableScore G g (canonicalSchedule G T) good) K [] tr
  have hLocal (i : ℕ) (hi : i<n) : |C.tallyPotentialError x0 p f s i-I i|≤d := by
    have hiK := hi.trans_le hn
    let j : Fin K := ⟨i,hiK⟩
    let U := truePathCursor G T K tr i
    let z := (pathReadAt K [] tr j).2
    have hUC : C.state i=U.state := hCursor j
    have hEqU : U=canonicalHistory G T (pathReadAt K [] tr j).1 := by
      simp only [U,truePathCursor,dite_eq_left hiK,j]
    have hInn : I i=canonicalCenteredScore G g (canonicalArrival U) z := by
      rw [hEqU]
      simp only [I,innovationOnPath,dite_eq_left hiK,predictableScore,canonicalSchedule,j,z,
        ite_eq_left (hGood j)]
    rw [hInn]
    have hMode := C.transitions i hiK
    generalize hCurState : C.state i=AA at hMode
    generalize hObs : C.obs i=oo at hMode
    generalize hNextState : C.state (i+1)=FF at hMode
    rw [hCurState] at hUC
    cases hMode with
    | pop x old hX born hn hBorn =>
      have hCur : U.state.queue.current=x::old := hUC ▸ hX
      have hx : C.parent x0 i=x := by
        simp [parent,active,hCurState,hUC,hCur]
      have hPop : i∈C.popIndices := by
        simp [popIndices,active,hCurState,hUC,hCur,hiK]
      have hbSet : C.births i=born.toFinset := by simp [births,hObs,observationBirth]
      have hr : z=some (.inl born.toFinset) := by
        simpa only [z,j,hObs,fifoArrival] using hRead j
      have hStamp : canonicalStamp U z=some (x,born.toFinset.toList) := by
        rw [hr]; simp [canonicalStamp,hCur]
      have hp : 0<(arrivalLaw G (canonicalArrival U)).mass z := by
        rw [hEqU]
        exact canonical_path_read_is_positive G T K [] tr hPos j
      have hBound := canonical_stamp_signed_drive G U z x _ hStamp hp g p b hb
      rw [fifo_weight_finset _ _ (nodup_toList _),toList_toFinset] at hBound
      simpa only [tallyPotentialError,ite_eq_left hPop,hx,hbSet,g] using hBound.trans (hDrift j)
    | restart x hEmpty hRet hD =>
      have hCur : U.state.queue.current=[] := by
        rw [hUC] at hEmpty
        exact List.append_eq_nil_iff.mp hEmpty |>.1
      have hPop : i∉C.popIndices := by
        have hE : active (C.state i).queue=[] := by rw [hCurState]; exact hEmpty
        simp [popIndices,hE]
      simp only [tallyPotentialError,ite_eq_right hPop,canonicalArrival,hCur]
      split <;> simpa only [canonicalCenteredScore,sub_self,abs_zero] using hd
  have hTot : |(∑ i∈range n,C.tallyPotentialError x0 p f s i)-
      intervalScalar I 0 n|≤(n:ℝ)*d := by
    unfold intervalScalar
    simp only [Nat.zero_add,←sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun i hi=>hLocal i (mem_range.mp hi)).trans_eq (by simp [nsmul_eq_mul]))
  have hh := abs_sub_le (∑ i∈range n,C.tallyPotentialError x0 p f s i) (intervalScalar I 0 n) 0
  simp only [sub_zero] at hh
  exact hh.trans ((add_le_add hTot hStat).trans_eq (add_comm _ _))

#print axioms actual_full_tally_cost_via_canonical_innovations
end
end JSP960.CriticalQuery.FixedSample
