module

public import SATEnergyFixedWindowPermuted
public import SATEnergyCanonicalBankTransport
@[expose] public section
open Response.ER

open scoped Classical
noncomputable section
namespace Response.SATModel.EnergyBridge.RepairClockInput
variable {V C C' J : Type} [Fintype V] [Fintype J]
variable {W : RepairClockInput V C} {T : RepairClockInput ℕ C'} (I : SlotView W T)

def SlotView.bankAddress {N : ℕ} (h : ∀ v,I.vars v<N) : V ↪ Fin N :=
  ⟨fun v => ⟨I.vars v,h v⟩,fun _ _ e => I.vars.injective (congrArg Fin.val e)⟩

def SlotView.resetPrivate {N L : ℕ} (h : ∀ v,I.vars v<N) (bank : FiniteClockBank (Fin N) L) :
    let localBank := restrictFiniteClockBank (I.bankAddress h) L bank
    SlotView (W.resetPrivate (rowOfPrivateBank localBank) localBank.2)
      (T.resetPrivate (rowOfAddress id bank) (fallbackOfAddress id bank)) where
  vars := I.vars
  clauses := I.clauses
  slots := I.slots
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

theorem avg_private_clause_same_slots {N L : ℕ} (h : ∀ v,I.vars v<N)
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
  have e := SlotView.failure_eq (I.resetPrivate h z) caps c
  change F (restrictFiniteClockBank (I.bankAddress h) L z)=_
  unfold F
  rw [← e]
  rfl

#print axioms SlotView.resetPrivate
#print axioms avg_private_clause_same_slots

end Response.SATModel.EnergyBridge.RepairClockInput
end
