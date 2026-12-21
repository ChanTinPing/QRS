module

public import SATEnergyFiniteBankRestrict
public import SATEnergyNamedPacketClock
@[expose] public section

/-! Assign the private rows after choosing the signed geometry. Restrict the
two independent iid banks to the same list of actually stored variables.
This identifies their expected root tests with no physical name equality
between the two banks. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge.RepairClockInput

def rowOfPrivateBank {V : Type} {L : ℕ} (z : FiniteClockBank V L) (x : V) (k : ℕ) :
    Option Bool×Bool :=
  if h : k<L then z.1 (x,⟨k,h⟩) else (none,false)

def fallbackOfAddress {V : Type} {N L : ℕ} (k : V → ℕ) (z : FiniteClockBank (Fin N) L) (v : V) : Bool :=
  if h : k v<N then z.2 ⟨k v,h⟩ else false

def rowOfAddress {V : Type} {N L : ℕ} (k : V → ℕ) (z : FiniteClockBank (Fin N) L) (v : V) (r : ℕ) :
    Option Bool×Bool :=
  if h : k v<N then rowOfPrivateBank z ⟨k v,h⟩ r else (none,false)

def resetPrivate {V C : Type} (W : RepairClockInput V C)
    (p : V → ℕ → Option Bool×Bool) (fb : V → Bool) : RepairClockInput V C :=
  { W with row := p, fallback := fb }

variable {V C C' J : Type} [Fintype V] [Fintype J]
variable {W : RepairClockInput V C} {T : RepairClockInput ℕ C'} (I : View W T)

def View.bankAddress {N : ℕ} (h : ∀ v,I.vars v<N) : V ↪ Fin N :=
  ⟨fun v => ⟨I.vars v,h v⟩,fun _ _ e => I.vars.injective (congrArg Fin.val e)⟩

def View.resetPrivate {N L : ℕ} (h : ∀ v,I.vars v<N) (bank : FiniteClockBank (Fin N) L) :
    let localBank := restrictFiniteClockBank (I.bankAddress h) L bank
    View (W.resetPrivate (rowOfPrivateBank localBank) localBank.2)
      (T.resetPrivate (rowOfAddress id bank) (fallbackOfAddress id bank)) where
  vars := I.vars
  clauses := I.clauses
  ports := I.ports
  active := I.active
  covers := I.covers
  hard := I.hard
  row v r := by
    change (if h' : I.vars v<N then rowOfPrivateBank bank ⟨I.vars v,h'⟩ r else (none,false))=
      rowOfPrivateBank (restrictFiniteClockBank (I.bankAddress h) L bank) v r
    rw [dite_eq_left (h v)]
    unfold rowOfPrivateBank
    split_ifs <;> rfl
  fallback v := by
    change (if h' : I.vars v<N then bank.2 ⟨I.vars v,h'⟩ else false)=_
    rw [dite_eq_left (h v)]
    rfl

def privateBankAvg {V : Type} [Fintype V] (δ : UnitInterval) (L : ℕ)
    (f : FiniteClockBank V L → ℝ) : ℝ :=
  Probe.avg (finiteClockBankLaw δ V L) f

theorem privateBankAvg_restrict {V J : Type} [Fintype V] [Fintype J]
    (δ : UnitInterval) (L : ℕ) (e : V ↪ J) (f : FiniteClockBank V L → ℝ) :
    privateBankAvg δ L (fun z => f (restrictFiniteClockBank e L z))=privateBankAvg δ L f := by
  unfold privateBankAvg
  rw [← restrictFiniteClockBank_law δ e L,avg_push]

theorem avg_private_clause_same_view {N L : ℕ} (h : ∀ v,I.vars v<N)
    (actual : V ↪ J) (δ : UnitInterval) (caps : List ℕ) (c : C) :
    privateBankAvg (V:=J) δ L (fun z =>
      let w := restrictFiniteClockBank actual L z
      if (W.resetPrivate (rowOfPrivateBank w) w.2).clauseFailure caps c then (1:ℝ) else 0) =
    privateBankAvg (V:=Fin N) δ L (fun z =>
      if (T.resetPrivate (rowOfAddress id z) (fallbackOfAddress id z)).clauseFailure caps (I.clauses c)
      then (1:ℝ) else 0) := by
  let F := fun z : FiniteClockBank V L =>
    if (W.resetPrivate (rowOfPrivateBank z) z.2).clauseFailure caps c then (1:ℝ) else 0
  change privateBankAvg δ L (fun z => F (restrictFiniteClockBank actual L z)) = _
  rw [privateBankAvg_restrict δ L actual F,← privateBankAvg_restrict δ L (I.bankAddress h) F]
  apply congrArg (privateBankAvg (V:=Fin N) δ L)
  funext z
  have e := View.clauseFailure_eq _ (I.resetPrivate h z) caps c
  change F (restrictFiniteClockBank (I.bankAddress h) L z)=_
  unfold F
  rw [← e]
  rfl

#print axioms View.resetPrivate
#print axioms avg_private_clause_same_view
end Response.SATModel.EnergyBridge.RepairClockInput