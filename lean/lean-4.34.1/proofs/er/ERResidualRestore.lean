module

public import ERResidualCode
public import ERReportRestoredVisible
@[expose] public section

/-! Encode the actual shorter row and its attachment on the original
physical addresses. The map is injective even for tuples with zero
likelihood. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩
open Response.ER.Pins

variable {Z₀ Y S J : Type} {rev : A → A} {m H t : ℕ}
  (R : Finset S) (r : S) (hr : r ∈ R)
  (e : Fin t ≃ SiblingSlots R r)
  [DecidableEq J] {root : J} (order : Fin t ≃ OtherPorts root)

def restorePins {T : ℕ} (a : ActualPins T (OldSlots R) A) : ActualPins T S A :=
  ⟨a.1,fun i => (keepAddress R (a.2 i).1,(a.2 i).2)⟩

omit [Fintype A] in
theorem restorePins_inj (T : ℕ) : Function.Injective (restorePins R (A:=A) (T:=T)) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  have d : a = b := congrArg Sigma.fst h
  subst b
  have eq := eq_of_heq (Sigma.mk.inj h).2
  have val : x = y := by
    funext i
    have hi := congrFun eq i
    exact Prod.ext (Prod.ext (Subtype.ext (congrArg (fun z => z.1.1) hi))
      (congrArg (fun z => z.1.2) hi)) (congrArg (fun z : (S × A) × Bool => z.2) hi)
  subst y
  rfl

def restoreLetters (old : OldSlots R → A) (fresh : J → A) (s : S) : A :=
  match (splitPhysical R r hr).symm s with
  | .inr _ => fresh root
  | .inl (.inl i) => old i
  | .inl (.inr j) => fresh (order (e.symm j)).val

omit [Fintype A] [DecidableEq J] in
theorem restore_root (old : OldSlots R → A) (fresh : J → A) :
    restoreLetters R r hr e order old fresh r = fresh root := by
  simp [restoreLetters,splitPhysical,hr]

omit [Fintype A] [DecidableEq J] in
theorem restore_old (old : OldSlots R → A) (fresh : J → A) (s : OldSlots R) :
    restoreLetters R r hr e order old fresh s.val = old s := by
  simp [restoreLetters,splitPhysical,s.property]


variable [Fintype S] [Fintype Z₀] [Fintype Y]
  (u : SingleStage rev Z₀ Y (OldSlots R) m 0 H) (T : ℕ)

abbrev OldRecord (t : ℕ) :=
  Σ _ : u.Row, Σ _ : ActualPins T (OldSlots R) A, Fin t → Fin H

def restoreCode (o : OldRecord (A:=A) R u T t) : PhysicalRecord T Y S A :=
  (o.1.val.1,encodedActualGraph R r hr (o.1.val.2,fun j =>
    (u.holeNumbering o.1 (o.2.2 (e.symm j))).val),restorePins R o.2.1)

theorem restoreCode_inj : Function.Injective (restoreCode R r hr e u T) := by
  rintro ⟨y,a,v⟩ ⟨z,b,w⟩ eq
  have labels : y.val.1 = z.val.1 := congrArg (fun o : PhysicalRecord T Y S A => o.1) eq
  have link := encoded_actual_graph_injective R r hr (congrArg (fun o => o.2.1) eq)
  have rows : y = z := Subtype.ext (Prod.ext labels (congrArg Prod.fst link))
  subst z
  have ph : a = b := restorePins_inj R T (congrArg (fun o => o.2.2) eq)
  subst b
  have loc : v = w := by
    funext i
    apply (u.holeNumbering y).injective
    apply Subtype.ext
    simpa only [Equiv.symm_apply_apply] using congrFun (congrArg Prod.snd link) (e i)
  subst w
  rfl

#print axioms restoreCode_inj
end Response.ERLower.Macro
