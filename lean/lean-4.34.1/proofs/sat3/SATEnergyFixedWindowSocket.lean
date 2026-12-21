module

public import SATEnergyFixedWindowTested
@[expose] public section

/-! Opening a clause actually exposes the two *other* variable halves.
Read them at their original positions.  The unsupported child in the
input cylinder is ignored exactly, including when k is not three. -/
noncomputable section
open scoped Classical ENNReal MeasureTheory ProbabilityTheory
open MeasureTheory Filter Set
set_option Elab.async false
set_option maxHeartbeats 650000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

abbrev Two := Stack × Stack
def siblings (s : Signs) (i : Fin 3) : Sibs := (i,s (frontOrder i 1),s (frontOrder i 2))
def resident (w : SignedClauseWorld) (i : Fin 3) (z : Two) : Pair :=
  plant (w.2 i) (literalClauseFront i w.1) (siblings w.2 i,z)
def otherPort (i : Fin 3) (b : Bool) := frontOrder i (if b then 2 else 1)
def ticket3 (w : SignedClauseWorld) (i : Fin 3) : Word := ⟨actualClauseSignedWord 0 w,i⟩
theorem ticket3_eq (w : SignedClauseWorld) (i : Fin 3) :
    ticket3 w i = actualClauseNamedRead 0 (w,i.val) := by
  have hi : (w,i.val).2 < (actualClauseSignedWord 0 (w,i.val).1).1 := i.isLt
  rw [actualClauseNamedRead,readNamedPhysicalPort,dite_eq_left hi]
  rfl

theorem resident_child (w : SignedClauseWorld) (i : Fin 3) (z : Two) (b : Bool) :
    step (resident w i z) b = graft (initialInput w (otherPort i b)) (if b then z.2 else z.1) := by
  have hb : decide (rootReceives w.1.2 (otherPort i b)) =
      (self (if b then (resident w i z).2.2.2.1 else (resident w i z).2.2.2.2) &&
        (resident w i z).2.1) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    cases b <;> fin_cases i <;> simp [otherPort,frontOrder,rootReceives,Fin.forall_fin_succ,
      resident,self,plant,graft,literalClauseFront,literalFront,rootWarning,warningRead,tripleMarkAt,
      and_comm,Equiv.swap_apply_def]
  unfold initialInput
  rw [hb]
  cases b <;> fin_cases i <;> rfl

theorem at0 (w : SignedClauseWorld) (i : Fin 3) :
    signedActualEdgeReport 0 (literalClauseFront i w.1,w.2 i) =
      (w.2 i,(defaultSignedEdge 0).2.1,rootWarning (tripleMarkAt w.1.2 i),
        decide (rootReceives w.1.2 i)) := by
  have e : (literalEdgeReport 0 (literalClauseFront i w.1)).1 = (defaultSignedEdge 0).2.1 := by
    funext j; fin_cases j; rfl
  have h : (literalEdgeBits (literalClauseFront i w.1)).2 =
      decide (rootReceives w.1.2 i) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    fin_cases i <;> simp [rootReceives,Fin.forall_fin_succ,rootWarning,tripleMarkAt,literalEdgeBits,
      literalClauseFront,literalFront]
  rw [←e,←h]
  fin_cases i <;> rfl

theorem resident_ticket3 (w : SignedClauseWorld) (i : Fin 3) (z : Two) :
    cRead (resident w i z) = ticket3 w i := by
  let y := resident w i z
  let v := fun j : Fin 3 => if j.val=0 then report y else arrive (step y (decide (j.val=2)))
  have he (j : Fin 3) : v j =
      signedActualEdgeReport 0 (literalClauseFront (frontOrder i j) w.1,w.2 (frontOrder i j)) := by
    fin_cases j
    · change report y = signedActualEdgeReport 0 (literalClauseFront (frontOrder i 0) w.1,w.2 (frontOrder i 0))
      rw [frontOrder_head]
      have e : (literalEdgeReport 0 (literalClauseFront i w.1)).1 = (defaultSignedEdge 0).2.1 := by
        funext j; fin_cases j; rfl
      change (w.2 i,(defaultSignedEdge 0).2.1,literalEdgeBits (literalClauseFront i w.1)) = _
      rw [← e]
      rfl
    · change arrive (step (resident w i z) false) = _
      rw [resident_child,at0]
      rfl
    · change arrive (step (resident w i z) true) = _
      rw [resident_child,at0]
      rfl
  have hfun : (fun j => v ((frontOrder i).symm j)) =
      (fun j => signedActualEdgeReport 0 (literalClauseFront j w.1,w.2 j)) := by
    funext j
    rw [he,Equiv.apply_symm_apply]
  change clause (frontOrder i) v = _
  unfold clause
  rw [hfun,frontOrder_head]
  rfl

#print axioms resident_ticket3
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
