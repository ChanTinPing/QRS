module

public import TrueFourCycleHigherOffActualPaletteProjection
public import TrueFourCycleHigherOffExcessInvariant
public import TrueFourCycleHigherOffCapSwapInvariant
public import BookJointSurvivalTranscriptMeasurable
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival.FirstRead JSP960.BookJointSurvival.Timeline
open MeasureTheory
open scoped Classical
noncomputable section
local instance : DecidableEq JSP960.RemovalProcess.Offer := Classical.decEq _

theorem higher_off_measurable_fibres_table {X J A : Type*}
    [MeasurableSpace X] [Fintype J] (f : X→J→A)
    (hf : ∀ j,MeasurableFibers (fun x=>f x j)) : MeasurableFibers f := by
  intro y
  simp only [funext_iff,Set.ofPred_forall]
  exact MeasurableSet.iInter (fun j=>hf j (y j))

def higherOffReadTable {O C K : Type*} [DecidableEq K]
    (kind : O→K) (t : Fin 4 × Bool→List (Action C O)) (i : Fin 4) (b : Bool) :
    Finset K := ((reads (t (i,b))).map kind).toFinset

def higherOffReplicaPlanFromTable {O C : Type*} {os : List JSP960.RemovalProcess.Offer} {W : ℕ}
    (kind : O→JSP960.RemovalProcess.Offer) (active : Finset (Fin 4))
    (shared : Fin W) (privateSlot : Fin 4→Fin W)
    (t : Fin 4 × Bool→List (Action C O)) :
    Equiv.Perm (JSP960.BookSingleSurvival.Catalog.OfferType os×Fin W) :=
  let pool := fun i=>higherOffReadTable kind t i false∪higherOffReadTable kind t i true
  match higherOffLeastIsolated active pool with
  | none => Equiv.refl _
  | some i => higherOffKeywisePerm (fun U=>if U∈pool i then Equiv.swap shared (privateSlot i) else Equiv.refl _)

theorem higher_off_measurable_clock_plan_from_actual_tapes {X O C : Type*}
    [MeasurableSpace X] [Fintype O] [Countable C]
    {os : List JSP960.RemovalProcess.Offer} {W : ℕ}
    (kind : O→JSP960.RemovalProcess.Offer) (active : Finset (Fin 4))
    (shared : Fin W) (privateSlot : Fin 4→Fin W)
    (get : (Fin 4×Bool)→X→O→ℝ) (hGet : ∀ j o,Measurable (fun x=>get j x o))
    (catalog : C→List O) (next : O→C) (k : ℕ) (root : Fin 4→C) :
    let trace := fun x (j : Fin 4×Bool) =>
      (timed (get j x) catalog next k (root j.1) (1:ℝ)).1
    MeasurableFibers (fun x => higherOffReplicaPlanFromTable (os:=os)
      kind active shared privateSlot (trace x)) := by
  intro trace
  have hh : MeasurableFibers trace := by
    apply higher_off_measurable_fibres_table
    intro j
    exact (timed_fibers (get j) (hGet j) catalog next k (root j.1)
      (fun _=>1) measurable_const).comp Prod.fst
  exact hh.comp (higherOffReplicaPlanFromTable (os:=os) kind active shared privateSlot)

#print axioms higher_off_measurable_clock_plan_from_actual_tapes
end
end JSP960.TrueFourCycle
