module

public import SATEnergyFixedWindowReadable
@[expose] public section
/-! Inserting the entrance at an arbitrary position j in its arm
orders the two arms according to the actual variable convention:
first all negative literals, then all positive literals. -/
noncomputable section
open scoped Classical
open MeasureTheory
set_option Elab.async false
set_option maxHeartbeats 240000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank
open RepairClockInput
namespace Order
variable {N : Bool → ℕ}

def splitArm (N : Bool → ℕ) : Option (Arm N) ≃ Option (Fin (N false)) ⊕ Fin (N true) where
  toFun
    | none => .inl none
    | some ⟨false,j⟩ => .inl (some j)
    | some ⟨true,j⟩ => .inr j
  invFun
    | .inl none => none
    | .inl (some j) => some ⟨false,j⟩
    | .inr j => some ⟨true,j⟩
  left_inv := by rintro (_|⟨_ | _,j⟩) <;> rfl
  right_inv := by rintro ((_ | j) | j) <;> rfl

def joined (i : Fin (N false+1)) :
    Option (Arm N) ≃ Fin (N false + 1) ⊕ Fin (N true) :=
  (splitArm N).trans ((finSuccEquiv' i).symm.sumCongr (Equiv.refl _))

def palm (flip : Bool) (i : Fin (N false+1)) : Order N :=
  if flip then ((joined (N:=N) i).trans finSumFinEquiv).trans
    (finCongr (by omega))
  else (((joined (N:=N) i).trans (Equiv.sumComm _ _)).trans finSumFinEquiv).trans
    (finCongr (by omega))

theorem palm_entry (flip : Bool) (i : Fin (N false+1)) :
    ((palm (N:=N) flip i) none).val = if flip then i.val else N true + i.val := by
  cases flip <;> rfl

theorem palm_same (flip : Bool) (i : Fin (N false+1)) (k : Fin (N false)) :
    tell (palm (N:=N) flip i) (false,k.val) =
      if flip then (i.succAbove k).val else N true + (i.succAbove k).val := by
  rw [good _ false _ k.isLt]
  cases flip <;> rfl

theorem palm_other (flip : Bool) (i : Fin (N false+1)) (k : Fin (N true)) :
    tell (palm (N:=N) flip i) (true,k.val) =
      if flip then (N false+1) + k.val else k.val := by
  rw [good _ true _ k.isLt]
  cases flip <;> rfl

def insert (flip : Bool) (i : Fin (N false+1)) (a : X 0) (f : Arm N → X 0) : Word :=
  assemble (palm (N:=N) flip i) (fun z => Option.elim z a f)

theorem insert_entry (flip : Bool) (i : Fin (N false+1)) (a : X 0) (f : Arm N → X 0) :
    arrival (insert flip i a f) = a :=
  enters _ _

theorem insert_port (flip : Bool) (i : Fin (N false+1)) (a : X 0) (f : Arm N → X 0)
    (s : Bool) (j : Fin (N s)) :
    (insert flip i a f).1.2 ((palm (N:=N) flip i) (some ⟨s,j⟩)) = f ⟨s,j⟩ :=
  congrArg (fun z => Option.elim z a f) ((palm (N:=N) flip i).symm_apply_apply _)
end Order

def frontOrder (i : Fin 3) : Equiv.Perm (Fin 3) :=
  if i.val=0 then Equiv.refl _
  else if i.val=1 then Equiv.swap 0 1
  else (Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 0 1)

theorem frontOrder_head (i : Fin 3) : frontOrder i 0 = i := by
  fin_cases i <;> decide

theorem frontOrder_slots (i : Fin 3) (f : Fin 3 → X 0) :
    (clause (frontOrder i) f).2 = i ∧
    (clause (frontOrder i) f).1.2 (frontOrder i 1) = f 1 ∧
    (clause (frontOrder i) f).1.2 (frontOrder i 2) = f 2 :=
  ⟨frontOrder_head i,congrArg f ((frontOrder i).symm_apply_apply _),
    congrArg f ((frontOrder i).symm_apply_apply _)⟩
#print axioms Order.palm_entry
#print axioms Order.insert_port
#print axioms frontOrder_slots
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank
end
