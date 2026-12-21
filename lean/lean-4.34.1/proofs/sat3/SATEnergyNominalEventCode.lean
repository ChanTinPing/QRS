module

public import SATEnergyNominalActualEvent
public import SATEnergyDecodedSupport
public import SATEnergyLiteralMarkDecoder
@[expose] public section

/-! Finite bounded event transcripts retain no physical copy label. The decoded fold
is the query state of the replacement reader; arbitrary inconsistent codes are harmless. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge
open SocketQueue

abbrev EncodedEvents (Z : Type) (L : ℕ) := Fin L → Option Z

def encodeEvents {Z : Type} (L : ℕ) (z : List Z) : EncodedEvents Z L := fun j => z[j.val]?

theorem encodeEvents_inj {Z : Type} (L : ℕ) {a b : List Z} (ha : a.length≤L) (hb : b.length≤L) :
    encodeEvents L a=encodeEvents L b ↔ a=b := by
  constructor
  · intro h
    apply List.ext_getElem?
    intro i
    by_cases hi : i<L
    · exact congrFun h ⟨i,hi⟩
    · have hh : L ≤ i := by omega
      rw [List.getElem?_eq_none (ha.trans hh),List.getElem?_eq_none (hb.trans hh)]
  · rintro rfl
    rfl

def decodeEvents {Z : Type} (L : ℕ) (q : EncodedEvents Z L) : List Z :=
  if h : ∃ zs : List Z,zs.length≤L ∧ encodeEvents L zs=q then Classical.choose h else []

theorem decodeEvents_encode {Z : Type} (L : ℕ) (q : List Z) (hq : q.length≤L) :
    decodeEvents L (encodeEvents L q)=q := by
  let h : ∃ z : List Z,z.length≤L ∧ encodeEvents L z=encodeEvents L q := ⟨q,hq,rfl⟩
  unfold decodeEvents
  rw [dite_eq_left h]
  exact (encodeEvents_inj L (Classical.choose_spec h).1 hq).mp (Classical.choose_spec h).2

def appendEvent {Z : Type} (L : ℕ) (q : EncodedEvents Z L) (z : Z) : EncodedEvents Z L :=
  encodeEvents L (decodeEvents L q++[z])

variable {X : Type} {n u p : ℕ} (v : Inventory p u) (tape : Fin n → X)

theorem physicalMarkReport_length
    (q : SocketQueue (MacroSocket n u) (MacroOwner n u p)) (zs : List (NominalEvent X u))
    (tr : List (MacroSocket n u×MacroSocket n u)) :
    (tr.foldl (physicalMarkReportStep v tape) (q,zs)).2.length=zs.length+tr.length := by
  induction tr generalizing q zs with
  | nil => simp
  | cons e tr ih =>
    simp only [List.foldl_cons,List.length_cons]
    rw [ih]
    simp only [physicalMarkReportStep,List.length_append,List.length_singleton]
    omega

def observeNominalReport (L : ℕ) (q : SocketQueue (MacroSocket n u) (MacroOwner n u p))
    (a : EncodedTrace (MacroSocket n u) L) : EncodedEvents (NominalEvent X u) L :=
  encodeEvents L (((unencodeTrace L a).foldl (physicalMarkReportStep v tape) (q,[])).2)

theorem observeNominalReport_queue (L : ℕ) (q : SocketQueue (MacroSocket n u) (MacroOwner n u p))
    (tr : List (MacroSocket n u×MacroSocket n u)) (h : tr.length≤L) :
    markQueue tape (physicalQueue (macroOwnerOf v) (macroOwnerSockets v) q tr).todo =
      (decodeEvents L (observeNominalReport v tape L q (encodeTrace L tr))).foldl
        (nominalAdvance v) (markQueue tape q.todo) := by
  rw [observeNominalReport,unencode_encodeTrace L tr h,decodeEvents_encode]
  · have H := actualNominal_replay v tape q tr
    dsimp only at H
    rw [physicalMarkReport_queue] at H
    exact H
  · simpa only [physicalMarkReport_length,List.length_nil,zero_add] using h

theorem observeNominalReport_append (L : ℕ) (q : SocketQueue (MacroSocket n u) (MacroOwner n u p))
    (tr : List (MacroSocket n u×MacroSocket n u)) (e : MacroSocket n u×MacroSocket n u)
    (h : tr.length+1≤L) :
    observeNominalReport v tape L q (encodeTrace L (tr++[e])) =
      appendEvent L (observeNominalReport v tape L q (encodeTrace L tr))
        (actualNominalEvent v tape (physicalQueue (macroOwnerOf v) (macroOwnerSockets v) q tr) e) := by
  have hh : tr.length≤L := (Nat.le_succ _).trans h
  have hhe : (tr++[e]).length≤L := by simpa only [List.length_append,List.length_singleton] using h
  simp only [observeNominalReport,unencode_encodeTrace L tr hh,unencode_encodeTrace L _ hhe,appendEvent]
  rw [decodeEvents_encode]
  · exact congrArg (encodeEvents L) (physicalNominalReport_append v tape q tr e)
  · simpa only [physicalMarkReport_length,List.length_nil,zero_add] using hh

#print axioms observeNominalReport_queue
#print axioms observeNominalReport_append
end Response.SATModel.EnergyBridge
