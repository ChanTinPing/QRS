module

public import SATReverseAddressMenu
public import SATReverseActualJointSummable
@[expose] public section

/-! Read the ancestral cut on the bare tree. A variable step specifies
its sign arm relative to the entry and the slot inside that arm; a
clause step gives the rank 0 or 1 in the ordered pair. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory 
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def pairSide (x : Bool) : RouteDigit := (false,if x then 1 else 0)

def evenAddress : (d : ℕ)→(s : BareShape d)→ShapeLeaves d s→List RouteDigit
  | 0,_,_ => []
  | d+1,s,i => (i.1.1,i.1.2.1.val)::pairSide i.1.2.2::
      evenAddress d (slotShape d s i.1) i.2

def oddAddress : (d : ℕ)→(s : BareShape (d+1))→OddLeafAddress d s→List RouteDigit
  | 0,_,i => [(i.1,i.2.val)]
  | d+1,s,i => (i.1.1,i.1.2.1.val)::pairSide i.1.2.2::
      oddAddress d (slotShape (d+1) s i.1) i.2

abbrev EvenEvent (k d : ℕ) :=
  Σ s : BareShape d, Σ _ : ShapeLeaves d s, ShapeLeaves d s→BareShape k
abbrev OddEvent (k d : ℕ) :=
  Σ s : BareShape (d+1), Σ _ : OddLeafAddress d s, ShapeLeaves (d+1) s→BareShape k

def evenMenu (k d : ℕ) : AddressMenu (k+d) (EvenEvent k d) where
  shape j := cutBareShape k d j.1 j.2.2
  code j := evenAddress d j.1 j.2.1
  cell j := BareConcealment.single k d j.1 j.2.2 j.2.1

def oddMenu (k d : ℕ) : AddressMenu (k+(d+1)) (OddEvent k d) where
  shape j := cutBareShape k (d+1) j.1 j.2.2
  code j := oddAddress d j.1 j.2.1
  cell j := BareConcealment.joint k (d+1) j.1 j.2.2
    (oddLeafPair d j.1 (j.2.1,false)) (oddLeafPair d j.1 (j.2.1,true))

theorem evenAddress_length (d : ℕ) (s : BareShape d) (i : ShapeLeaves d s) :
    (evenAddress d s i).length=2*d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [evenAddress,List.length_cons,List.length_cons,ih]
    omega

theorem oddAddress_length (d : ℕ) (s : BareShape (d+1)) (i : OddLeafAddress d s) :
    (oddAddress d s i).length=2*d+1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [oddAddress,List.length_cons,List.length_cons,ih]
    omega

#print axioms evenAddress_length
#print axioms oddAddress_length
end Response.SATModel.ReverseReport
