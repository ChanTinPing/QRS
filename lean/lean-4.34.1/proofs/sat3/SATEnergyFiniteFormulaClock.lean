module

public import SATEnergyActualCappedRepair
@[expose] public section

/-!
# The same capped assignment is defined on a finite SAT input

Only the incident port, its literal sign, active clause indicator,
hard mark and local labels enter the program. Reading a finite
formula uses the same rules as reading the named planted tree. This
file does not assume or assert an asymptotic law for their views.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge

structure RepairClockInput (V C : Type) where
  port : C → Fin 3 → V × Bool
  active : C → Prop
  hard : V → Option Bool
  row : V → ℕ → Option Bool × Bool
  fallback : V → Bool

namespace RepairClockInput
variable {V C : Type} (W : RepairClockInput V C)

abbrev Hist (C : Type) := (C × Fin 3) → ℕ → Prop

def proposal (v : V) (r : ℕ) (b : Bool) : Prop := (W.row v r).1=some b
def tie (e : C × Fin 3) (r : ℕ) : Bool := frameBit (W.port e.1 e.2).2 (W.row (W.port e.1 e.2).1 r).2
def default (e : C × Fin 3) : Bool := frameBit (W.port e.1 e.2).2 (W.fallback (W.port e.1 e.2).1)

def route (v e : C × Fin 3) (b : Bool) : Prop :=
  v.1≠e.1 ∧ (W.port v.1 v.2).1=(W.port e.1 e.2).1 ∧
    (W.port v.1 v.2).2=frameBit (W.port e.1 e.2).2 b

def request (H : Hist C) (e : C × Fin 3) : BinaryRequests :=
  fun r b => W.proposal (W.port e.1 e.2).1 r (frameBit (W.port e.1 e.2).2 b) ∨
    ∃ v,W.route v e b ∧ H v r

def soft (e : C × Fin 3) : Prop := W.hard (W.port e.1 e.2).1=none
def noHard (c : C) : Prop := ∀ j,W.hard (W.port c j).1 ≠ some (W.port c j).2

def ready (H : Hist C) (r : ℕ) (e : C × Fin 3) (k : Fin 3) : Prop :=
  W.active e.1 ∧ W.noHard e.1 ∧ W.soft e ∧
    k≠e.2 ∧ W.soft (e.1,k) ∧ firstClock r (W.request H (e.1,k))=r ∧
      ∀ l,l≠k → l≠e.2 → W.soft (e.1,l) →
        firstClock r (W.request H (e.1,l))<r ∧
          clockBit r (W.request H (e.1,l)) (W.tie (e.1,l)) (W.default (e.1,l))=false

def seed (H : Hist C) (r : ℕ) (e : C × Fin 3) : Prop :=
  ∃ k,W.ready H r e k ∧ W.proposal (W.port e.1 k).1 r (frameBit (W.port e.1 k).2 false)

def follow (H : Hist C) (r : ℕ) (v e : C × Fin 3) : Prop :=
  ∃ k,W.ready H r e k ∧ W.route v (e.1,k) false

def write (r m : ℕ) (H : Hist C) : Hist C :=
  fun e t => if t=r then pathSupports (W.seed H r) (W.follow H r) m e else H e t

def replay (P : RepairClockInput V C) : ℕ → List ℕ → Hist C → Hist C
  | _,[],H => H
  | r,m::rest,H => replay P (r+1) rest (P.write r m H)

def variableReq (H : Hist C) (v : V) : BinaryRequests :=
  fun r b => W.proposal v r b ∨ ∃ e : C × Fin 3,
    (W.port e.1 e.2).1=v ∧ (W.port e.1 e.2).2=b ∧ H e r

def assignFrom (H : Hist C) (L : ℕ) (v : V) : Bool :=
  match W.hard v with
  | some b => b
  | none => clockBit L (W.variableReq H v) (fun t => (W.row v t).2) (W.fallback v)

def assign (caps : List ℕ) (v : V) : Bool :=
  W.assignFrom (W.replay 0 caps (fun _ _ => False)) caps.length v

end RepairClockInput

def actualTreeClockInput (w : RootClockWorld) :
    RepairClockInput PhysicalRootVariable PhysicalRootClause where
  port := namedRootPort
  active := rootClauseExists w.1.1
  hard := sceneHardMark w.1
  row := w.2.1
  fallback := w.2.2

theorem actualTreeClockInput_write (w : RootClockWorld) (r m : ℕ) (H : ActualHistory) :
    (actualTreeClockInput w).write r m H = capWrite w r m H := rfl

theorem actualTreeClockInput_replay (w : RootClockWorld) (r : ℕ) (caps : List ℕ) (H : ActualHistory) :
    (actualTreeClockInput w).replay r caps H = replayClockCaps w r caps H := by
  induction caps generalizing r H with
  | nil => rfl
  | cons m caps ih =>
    change (actualTreeClockInput w).replay (r+1) caps ((actualTreeClockInput w).write r m H) = _
    exact ih (r+1) (capWrite w r m H)

theorem actualTreeClockInput_assign (w : RootClockWorld) (caps : List ℕ) (v : PhysicalRootVariable) :
    (actualTreeClockInput w).assign caps v =
      physicalAssignFrom w (replayClockCaps w 0 caps (actualClockHistory w 0)) caps.length v := by
  unfold RepairClockInput.assign
  rw [actualTreeClockInput_replay]
  rfl

def formulaClockInput {n m : ℕ} (F : Formula n m) (hard : Fin n → Option Bool)
    (row : Fin n → ℕ → Option Bool × Bool) (fallback : Fin n → Bool) :
    RepairClockInput (Fin n) (Fin m) where
  port := F
  active := fun _ => True
  hard := hard
  row := row
  fallback := fallback

#print axioms actualTreeClockInput_write
#print axioms actualTreeClockInput_assign
end Response.SATModel.EnergyBridge
