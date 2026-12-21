module

public import SATEnergyFixedWindowStackPalm
@[expose] public section

/-! Reading a variable after the stack split: only the single insertion
rank can affect its own public word. Every child test in the product
keeps that same rank. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest


def sizes (p : WholeHalf) (a : Bool) := (actualArm p a).1
abbrev Slot (p : WholeHalf) := Fin (sizes p false + 1)
def entryV (s q : Bool) (r : MarkedPath) : X 0 :=
  (s,(defaultSignedEdge 0).2.1,rootWarning r,q)
def leafV (s q : Bool) (p : WholeHalf) (r : MarkedPath) (c : PhysicalClauseIndex p) : X 0 :=
  (shade s c.1,(defaultSignedEdge 0).2.1,issue q p r c.1,
    groupedWarningBits p (decodeActualClauseReports p r) c)
def wordV (s q : Bool) (p : WholeHalf) (r : MarkedPath) (j : Slot p) : Word :=
  Order.assemble (Order.palm (N:=sizes p) (!s) j) (fun
    | none => entryV s q r
    | some c => leafV s q p r c)
def slotV (s : Bool) (p : WholeHalf) (j : Slot p) (c : PhysicalClauseIndex p) : ℕ :=
  Order.tell (Order.palm (N:=sizes p) (!s) j) (addr c)
def queryV {k : ℕ} (T : Fin k → Cyl) (s : Bool) (p : WholeHalf) (j : Slot p)
    (c : PhysicalClauseIndex p) : Cyl :=
  if h : slotV s p j c < k then T ⟨_,h⟩ else .any

theorem wordV_eq (s q : Bool) (p : WholeHalf) (r : MarkedPath) (z : Stack) :
    vRead (own s q p r z) = wordV s q p r ((z []).1 (sizes p false)) := by
  unfold vRead wordV
  refine congrArg (Order.assemble (Order.palm (N:=sizes p) (!s) ((z []).1 (sizes p false)))) ?_
  funext a
  rcases a with _|⟨b,j⟩ <;> rfl

def valueV {k : ℕ} (T : Fin k → Cyl) (s q : Bool) (p : WholeHalf) (r : MarkedPath)
    (j : Slot p) (c : PhysicalClauseIndex p) (u : Letter) :=
  childValue (queryV T s p j c) (shade s c.1) (issue q p r c.1) p c u

def sumV {k : ℕ} (P : RootGate) (T : Fin k → Cyl) (s q : Bool) (p : WholeHalf)
    (r : MarkedPath) (j : Slot p) :=
  if rootAccept k P (wordV s q p r j) then
    ∏ c, valueV T s q p r j c (decodeActualClauseReports p r c)
  else 0

theorem rank_le {k : ℕ} (P : RootGate) (T : Fin k → Cyl) (s q : Bool) (p : WholeHalf)
    (r : MarkedPath) :
    integralVar (.openWord k P T) (s,q,p,r) ≤ rankMean (sizes p false) (sumV P T s q p r) := by
  let f := fun j c => childTest (queryV T s p j c) (shade s c.1) (issue q p r c.1)
    p c (decodeActualClauseReports p r c)
  have hf (j c) : Measurable (f j c) :=
    (childTest_m _ _ _ _ _).comp (measurable_const.prodMk measurable_id)
  have hb (j c z) : f j c z ∈ Icc (0:ℝ) 1 := testPair_b _ _
  have hi : Integrable (fun z => event (.openWord k P T) (own s q p r z)) stack :=
    bounded (((measurable_event _).comp graft_m).comp (measurable_const.prodMk measurable_id))
      (fun _ => event_b _ _)
  refine fork_average (sizes p false) (addr_inj p) hi
    (fun j => rootAccept k P (wordV s q p r j)) f hf hb ?_
  intro z
  let j := (z []).1 (sizes p false)
  change event (.openWord k P T) (own s q p r z) ≤
    if rootAccept k P (wordV s q p r j) then ∏ c, f j c (seedAt c z) else 0
  unfold event
  split
  next h =>
    rw [accept] at h
    obtain ⟨hl,hp,ht⟩ := h
    have he : rootAccept k P (wordV s q p r j) = true := by
      change rootAccept k P (wordV s q p r ((z []).1 (sizes p false))) = true
      rw [← wordV_eq,rootAccept,hl,hp]; simp
    rw [ite_eq_left he]
    refine le_of_eq (Finset.prod_eq_one (fun c _ => ?_)).symm
    unfold f
    rw [←spawn_test,queryV]
    split
    next hj =>
      exact ite_eq_left (ht c.1 c.2.val c.2.isLt ⟨_,hj⟩ rfl)
    simp [testPair,accept]
  split
  · exact Finset.prod_nonneg (fun _ _ => (hb _ _ _).1)
  exact le_rfl

#print axioms rank_le
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
