module

public import SATEnergyActualRootHardCover
public import SATEnergyCountableClockClosure
public import SATEnergySharedAssignment
@[expose] public section

/-!
# Actual synchronous clocks on the named countable rooted formula

The bare names, warning-based hard marks, and local label arrays are
all retained. Requests for a fixed testing port use that port's actual
variable, erase only the testing clause, and leave earlier rounds
frozen. Each current emitted request is an actual label seed or is
supported by one current request at a physical predecessor.
-/
noncomputable section
open scoped Classical
open MeasureTheory Finset
namespace Response.SATModel.EnergyBridge

abbrev ActualRootPort := PhysicalRootClause × Fin 3
abbrev ClockSiteLabels := (PhysicalRootVariable → ℕ → Option Bool × Bool) × (PhysicalRootVariable → Bool)
abbrev RootClockWorld := RootClauseScene × ClockSiteLabels
abbrev ActualHistory := ActualRootPort → ℕ → Prop

def trueProposal (w : RootClockWorld) (v : PhysicalRootVariable) (r : ℕ) (value : Bool) : Prop :=
  (w.2.1 v r).1 = some value

def trueTie (w : RootClockWorld) (c : PhysicalRootClause) (j : Fin 3) (r : ℕ) : Bool :=
  frameBit (namedRootPort c j).2 (w.2.1 (namedRootPort c j).1 r).2

def trueFallback (w : RootClockWorld) (c : PhysicalRootClause) (j : Fin 3) : Bool :=
  frameBit (namedRootPort c j).2 (w.2.2 (namedRootPort c j).1)

def makesValue (src dst : ActualRootPort) (b : Bool) : Prop :=
  src.1 ≠ dst.1 ∧ (namedRootPort src.1 src.2).1 = (namedRootPort dst.1 dst.2).1 ∧
    (namedRootPort src.1 src.2).2 = frameBit (namedRootPort dst.1 dst.2).2 b

def trueCavityReq (w : RootClockWorld) (past : ActualHistory) (c : PhysicalRootClause)
    (j : Fin 3) : BinaryRequests :=
  fun r b => trueProposal w (namedRootPort c j).1 r (frameBit (namedRootPort c j).2 b) ∨
    ∃ prev : ActualRootPort,makesValue prev (c,j) b ∧ past prev r

def trueSoft (w : RootClockWorld) (c : PhysicalRootClause) (j : Fin 3) : Prop :=
  sceneHardMark w.1 (namedRootPort c j).1 = none

def trueNoHard (w : RootClockWorld) (c : PhysicalRootClause) : Prop :=
  ∀ j,sceneHardMark w.1 (namedRootPort c j).1 ≠ some (namedRootPort c j).2

def helperReady (w : RootClockWorld) (past : ActualHistory) (r : ℕ)
    (dst : ActualRootPort) (k : Fin 3) : Prop :=
  rootClauseExists w.1.1 dst.1 ∧ trueNoHard w dst.1 ∧ trueSoft w dst.1 dst.2 ∧
    k ≠ dst.2 ∧ trueSoft w dst.1 k ∧ firstClock r (trueCavityReq w past dst.1 k) = r ∧
      ∀ l,l ≠ k → l ≠ dst.2 → trueSoft w dst.1 l →
        firstClock r (trueCavityReq w past dst.1 l) < r ∧
          clockBit r (trueCavityReq w past dst.1 l) (trueTie w dst.1 l) (trueFallback w dst.1 l) = false

def trueRoundSeed (w : RootClockWorld) (past : ActualHistory) (r : ℕ) (dst : ActualRootPort) : Prop :=
  ∃ k,helperReady w past r dst k ∧
    trueProposal w (namedRootPort dst.1 k).1 r (frameBit (namedRootPort dst.1 k).2 false)

def trueRoundFollow (w : RootClockWorld) (past : ActualHistory) (r : ℕ)
    (src dst : ActualRootPort) : Prop :=
  ∃ k,helperReady w past r dst k ∧ makesValue src (dst.1,k) false

def trueRound (w : RootClockWorld) (past : ActualHistory) (r : ℕ) : ActualRootPort → Prop :=
  OrderHom.lfp (routeRound (trueRoundSeed w past r) (trueRoundFollow w past r))

def writeActualRound (past : ActualHistory) (r : ℕ) (current : ActualRootPort → Prop) :
    ActualHistory :=
  fun e t => if t = r then current e else past e t

theorem actualRound_update (w : RootClockWorld) (past : ActualHistory) (r : ℕ) (dst : ActualRootPort) :
    trueRound w past r dst ↔ ∃ k,helperReady w past r dst k ∧
      trueCavityReq w (writeActualRound past r (trueRound w past r)) dst.1 k r false := by
  have hfix := congrFun (OrderHom.map_lfp (routeRound (trueRoundSeed w past r)
    (trueRoundFollow w past r))) dst
  have he : (trueRoundSeed w past r dst ∨
      ∃ src,trueRound w past r src ∧ trueRoundFollow w past r src dst) =
      trueRound w past r dst := hfix
  rw [← he]
  constructor
  · rintro (⟨k,hk,h⟩|⟨src,hf,k,hk,hm⟩)
    · exact ⟨k,hk,Or.inl h⟩
    · exact ⟨k,hk,Or.inr ⟨src,hm,by simp [writeActualRound,hf]⟩⟩
  · rintro ⟨k,hk,hs|⟨src,hm,hf⟩⟩
    · exact Or.inl ⟨k,hk,hs⟩
    · exact Or.inr ⟨src,by simpa [writeActualRound] using hf,⟨k,hk,hm⟩⟩

theorem trueRound_no_invented_requests (w : RootClockWorld) (past : ActualHistory) (r : ℕ)
    (e : ActualRootPort) :
    trueRound w past r e ↔ ∃ d,pathSupports (trueRoundSeed w past r) (trueRoundFollow w past r) d e :=
  leastRound_has_path _ _ _

def actualClockHistory (w : RootClockWorld) : ℕ → ActualHistory
  | 0 => fun _ _ => False
  | r+1 =>
    let old := actualClockHistory w r
    writeActualRound old r (trueRound w old r)

theorem actualClockHistory_preserves (w : RootClockWorld) (r : ℕ) (e : ActualRootPort)
    {u : ℕ} (hu : u ≠ r) : actualClockHistory w (r+1) e u = actualClockHistory w r e u :=
  ite_eq_right hu

theorem actualClockHistory_writes (w : RootClockWorld) (r : ℕ) (e : ActualRootPort) :
    actualClockHistory w (r+1) e r = trueRound w (actualClockHistory w r) r e :=
  ite_eq_left rfl

theorem actualClockHistory_frozen (w : RootClockWorld) (a b : ℕ) (hab : a ≤ b)
    (e : ActualRootPort) (t : ℕ) (ht : t<a) :
    actualClockHistory w b e t = actualClockHistory w a e t := by
  induction b,hab using Nat.le_induction with
  | base => rfl
  | succ b h ih =>
    rw [actualClockHistory_preserves w b e (ne_of_lt (ht.trans_le h)),ih]

theorem actualClockHistory_late (w : RootClockWorld) (r : ℕ) (e : ActualRootPort)
    (t : ℕ) (ht : r ≤ t) : ¬actualClockHistory w r e t := by
  induction r with
  | zero => exact id
  | succ r ih =>
    rw [actualClockHistory_preserves w r e (ne_of_gt (Nat.lt_of_succ_le ht))]
    exact ih (Nat.le_of_succ_le ht)

#print axioms actualRound_update
#print axioms trueRound_no_invented_requests
#print axioms actualClockHistory_frozen
end Response.SATModel.EnergyBridge