module

public import SATEnergyNominalActualEvent
@[expose] public section

/-! A nominal report without an abort is a clean actual window. The failure probe
can therefore simply return one on an abort, without inspecting hidden geometry. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge
open SocketQueue

variable {X A : Type} {n u p : ℕ} (v : Inventory p u) (tape : Fin n → X)
variable {rev : A → A} {col : MacroSocket n u → A}

theorem physicalNominalReport_mono
    (q : SocketQueue (MacroSocket n u) (MacroOwner n u p)) (dummy : MacroSocket n u)
    (P : Pairing rev col) {k L : ℕ} (hk : k≤L) :
    let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
    ∀ a ∈ physicalNominalReport v tape q (mateTrace P next k),
      a∈physicalNominalReport v tape q (mateTrace P next L) := by
  let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
  change ∀ a ∈ physicalNominalReport v tape q (mateTrace P next k),
    a∈physicalNominalReport v tape q (mateTrace P next L)
  induction L,hk using Nat.le_induction with
  | base => exact fun _ h => h
  | succ L hL ih =>
    intro a ha
    rw [mateTrace,physicalNominalReport_append]
    exact List.mem_append_left _ (ih a ha)

theorem noAbort_of_report
    (q : SocketQueue (MacroSocket n u) (MacroOwner n u p))
    (hq : Valid (macroOwnerOf v) ∅ q) (dummy : MacroSocket n u)
    (P : Pairing rev col) (L : ℕ)
    (ok : let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
      NominalEvent.abort ∉ physicalNominalReport v tape q (mateTrace P next L)) :
    LiteralNoAbort (macroOwnerOf v) (macroOwnerSockets v) q dummy P L := by
  let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
  intro k hk
  let tr := mateTrace P next k
  let z := physicalQueue (macroOwnerOf v) (macroOwnerSockets v) q tr
  let x := next tr
  change z.todo≠[] → macroOwnerOf v (P.mate x)∉z.owners
  intro live hold
  have h := actualNominalEvent_live v tape q hq dummy P P k rfl
  change actualNominalEvent v tape z (x,P.mate x) =
    (if z.todo=[] then .idle else if P.Hole x then .abort else
      if macroOwnerOf v (P.mate x)∈z.owners then .abort else .got (sideMark tape (P.mate x))) at h
  have he : actualNominalEvent v tape z (x,P.mate x)=.abort := by
    rw [h,ite_eq_right live]
    by_cases hh : P.Hole x
    · exact ite_eq_left hh
    · rw [ite_eq_right hh,ite_eq_left hold]
  change NominalEvent.abort ∉ physicalNominalReport v tape q (mateTrace P next L) at ok
  apply ok
  apply physicalNominalReport_mono v tape q dummy P (Nat.succ_le_of_lt hk) .abort
  rw [mateTrace,physicalNominalReport_append]
  apply List.mem_append_right
  change NominalEvent.abort ∈ [actualNominalEvent v tape z (x,P.mate x)]
  rw [he]
  exact List.mem_singleton_self _

#print axioms noAbort_of_report
end Response.SATModel.EnergyBridge
