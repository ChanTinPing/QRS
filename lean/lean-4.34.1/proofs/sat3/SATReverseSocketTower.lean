module

public import SATReverseCensorMetric
@[expose] public section

/-! The variable step gathers the array of ordered children at its signed
sockets. We first give an array-level interchange between gathering slots
and cutting each of their two children one level lower. -/
noncomputable section
open scoped Classical
open MeasureTheory Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

abbrev Socket (m n : ℕ) := Σ a : Bool, Fin (if a then n else m)
abbrev SocketBit (m n : ℕ) := Socket m n × Bool

def assemble {d m n : ℕ} (f : SocketBit m n → BareShape d) : BareShape (d+1) :=
  (⟨m,fun i=>(f (⟨false,i⟩,false),f (⟨false,i⟩,true))⟩,
   ⟨n,fun i=>(f (⟨true,i⟩,false),f (⟨true,i⟩,true))⟩)

def locate {d m n : ℕ} (f : SocketBit m n → BareShape d) :
    ShapeSlot d (assemble f) → SocketBit m n
  | ⟨false,i,b⟩ => (⟨false,i⟩,b)
  | ⟨true,i,b⟩ => (⟨true,i⟩,b)

def socketLabels {k d m n : ℕ} (f : SocketBit m n → BareShape d)
    (u : ∀ j,ShapeLeaves d (f j)→BareShape k) :
    ShapeLeaves (d+1) (assemble f)→BareShape k
  | ⟨⟨false,i,false⟩,l⟩ => u (⟨false,i⟩,false) l
  | ⟨⟨false,i,true⟩,l⟩ => u (⟨false,i⟩,true) l
  | ⟨⟨true,i,false⟩,l⟩ => u (⟨true,i⟩,false) l
  | ⟨⟨true,i,true⟩,l⟩ => u (⟨true,i⟩,true) l

theorem socketLabels_interchange {k d m n : ℕ} (f : SocketBit m n → BareShape d)
    (u : ∀ j,ShapeLeaves d (f j)→BareShape k) :
    cutBareShape k (d+1) (assemble f) (socketLabels f u) =
      assemble (d:=k+d) (fun j=>cutBareShape k d (f j) (u j)) := by
  rw [cutBareShape]
  rfl

def slotTag {m n : ℕ} (j : Socket m n) : RouteDigit := (j.1,j.2.val)

theorem slotTag_injective {m n : ℕ} : Function.Injective (slotTag (m:=m) (n:=n)) := by
  rintro ⟨b,i⟩ ⟨e,j⟩ h
  have he : b=e := congrArg Prod.fst h
  subst e
  have hi : i=j := Fin.ext (congrArg Prod.snd h)
  subst j
  rfl

#print axioms socketLabels_interchange
end Response.SATModel.ReverseReport
