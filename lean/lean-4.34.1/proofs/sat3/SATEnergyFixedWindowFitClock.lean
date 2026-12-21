module

public import SATEnergyFixedWindowSlots
public import SATEnergyFixedWindowGauges
public import SATEnergyFixedWindowPlay
@[expose] public section

/-! A transport witness need only give agreement of the signed geometric
part with the physical window. The bank restriction, permutation and
change of coordinate of the clock responses are proved here. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 200000
open scoped Classical ENNReal Topology
open MeasureTheory Filter Response.ER Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn Schedule RepairClockInput FixedBank
attribute [local instance 2500] FixedBank.bankFin
attribute [local instance] listSpace listSingle

namespace FixedBank
variable {V C : Type} [Fintype V] (W : RepairClockInput V C)
    (P : Finset NamedLiteral) (M : Finset (ℕ × Option Bool))

def targetClock := packetClock P (getHard M) (fun _ _ => (none,false)) (fun _ => false)
def average (δ : UnitInterval) (caps : List ℕ) (c : C) : ℝ :=
  privateBankAvg (V:=V) δ caps.length (fun z =>
    if (W.resetPrivate (rowOfPrivateBank z) z.2).clauseFailure caps c then 1 else 0)

/-- No condition at all on private marks or on the ordering of the slots. -/
structure Match (c : C) (L : ℕ) where
  frame : V → Bool
  vars : V ↪ ℕ
  clauses : C ↪ ℕ
  slots : C → Equiv.Perm (Fin 3)
  ports : ∀ i j,(targetClock P M).port (clauses i) (slots i j) =
    (vars (W.port i j).1,frameGauge (frame (W.port i j).1) (W.port i j).2)
  active : ∀ i,packetComplete P (clauses i) ↔ W.active i
  covers : ∀ i,packetComplete P i → ∃ j,clauses j=i
  hard : ∀ v,getHard M (vars v)=(W.hard v).map (frameGauge (frame v))
  small : ∀ v,vars v<L+1
  root : clauses c=0

theorem score_match (δ : UnitInterval) (caps : List ℕ) (c : C) (L : ℕ)
    (a : Match W P M c L) :
    score (FixedBank.law δ caps L) (play caps L P M) ≤ average W δ caps c := by
  let U := (W.literalGauge a.frame).resetPrivate (fun _ _ => (none,false)) (fun _ => false)
  let T := targetClock P M
  let I : SlotView U T := {
    vars := a.vars
    clauses := a.clauses
    slots := a.slots
    ports := a.ports
    active := a.active
    covers := a.covers
    hard := a.hard
    row := fun _ _ => rfl
    fallback := fun _ => rfl }
  let F := fun z : FiniteClockBank V caps.length =>
    if (U.resetPrivate (rowOfPrivateBank z) z.2).clauseFailure caps c then (1:ℝ) else 0
  have he : privateBankAvg δ caps.length F =
      privateBankAvg (V:=Fin (L+1)) δ caps.length (fun z =>
        if (T.resetPrivate (rowOfAddress id z) (fallbackOfAddress id z)).clauseFailure caps 0
        then (1:ℝ) else 0) := by
    have hp := avg_private_clause_same_slots I (L:=caps.length) a.small
      (Function.Embedding.refl V) δ caps c
    have hs : I.clauses c=0 := a.root
    rw [hs] at hp
    exact (privateBankAvg_restrict δ caps.length (Function.Embedding.refl V) F).symm.trans hp
  have hg : privateBankAvg δ caps.length F = average W δ caps c :=
    finiteClockAvg_same_literalFrame W a.frame δ caps c
  rw [← hg,he]
  apply Probe.mono
  intro z
  simp only [play,decide_eq_true_eq]
  have hi (A B : Prop) : (if A ∧ B then (1:ℝ) else 0) ≤ (if B then 1 else 0) := by
    by_cases h : B
    · simp only [h,and_true,ite_true]
      split <;> norm_num
    simp [h]
  let R := packetClock P (getHard M) (rowOfAddress id z) (fallbackOfAddress id z)
  exact hi (R.active 0) (R.clauseFailure caps 0)

theorem conditional (δ : UnitInterval) (x : RootClauseScene) (caps : List ℕ) :
    (actualClockLabelLaw δ).real {z | (x,z)∈cappedRootFailure caps} =
      average ((blankActualClock x).storedClock (trueClockWindow x caps) ∅) δ caps
        ⟨none,trueClockWindow_root x caps⟩ := by
  rw [trueClockWindow_conditional_failureLaw]
  rfl

def Fits (caps : List ℕ) (x : RootClauseScene) (l : List (LogEntry (X 0))) : Prop :=
  ∀ L N, Valid L l N →
    Nonempty (Match ((blankActualClock x).storedClock (trueClockWindow x caps) ∅)
      (edgePacket N l) (markPacket N (visibleHit 0) l) ⟨none,trueClockWindow_root x caps⟩ L)

theorem fits_test (δ : UnitInterval) (caps : List ℕ) (x : RootClauseScene) (L : ℕ)
    (p : AtWordPort (X 0)) (l : List (LogEntry (X 0))) (h : Fits caps x l) :
    Probe.avg (FixedBank.law δ caps L)
      (fun i => if FixedBank.test δ caps L (visibleHit 0) i p l then (1:ℝ) else 0) ≤
        (actualClockLabelLaw δ).real {z | (x,z)∈cappedRootFailure caps} := by
  apply test_le _ _ _ _ _ _ _ measureReal_nonneg
  intro N hn
  rw [conditional]
  exact score_match _ _ _ _ _ _ _ (h L N hn).some

#print axioms score_match
#print axioms fits_test
end FixedBank
end Response.SATModel.EnergyBridge.WindowTrace
end
