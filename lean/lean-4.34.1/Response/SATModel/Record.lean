module

public import Response.QRS.Foundation
public import Response.SAT.Node
@[expose] public section

/-!
# The original signed SAT site as a Query–Response System

Read side one, side two and the free case as three distinct retained
masses. One more pair of independent arms acts by a one-slot response
on these three letters. Swapping the two new arms gives its reverse
on arbitrary raw masses, not just on normalized reports.
-/
noncomputable section
namespace Response.SATModel.Field
open SAT (Input)

def step (u p : Input) := (SAT.mult u.1 p.1, SAT.mult u.2 p.2)

def join (r : ℝ) (p q : Input) :=
  p.1.val*q.2.val + p.2.val*q.1.val - r*(p.1.val*p.2.val)*(q.1.val*q.2.val)

namespace Record
open QRS
open ER (UnitInterval)
open scoped NNReal

def bit (x : UnitInterval) : Mass Bool :=
  fun b => if b then ⟨x.val,x.property.1⟩ else ⟨1-x.val,sub_nonneg.mpr x.property.2⟩

@[simp] theorem bit_pass (x : UnitInterval) : (bit x true:ℝ)=x.val := rfl
@[simp] theorem bit_skip (x : UnitInterval) : (bit x false:ℝ)=1-x.val := rfl

def site (f : Bool → Mass Bool) : Mass (Fin 3) :=
  ![f false true * f true false, f false false * f true true, f false true * f true true]

def series (p : Input) : Mass (Fin 3) :=
  site (fun j => if j then bit p.2 else bit p.1)

def attach (u : Input) (x : Mass (Fin 3)) : Mass (Fin 3) :=
  ![bit u.1 true * (x 0 + bit u.2 false * x 2),
    bit u.2 true * (x 1 + bit u.1 false * x 2),
    bit u.1 true * bit u.2 true * x 2]

def relay (u : Input) (f : Unit → Mass (Fin 3)) := attach u (f ())

def across (x y : Mass (Fin 3)) : ℝ≥0 :=
  x 0 * (y 1 + y 2) + x 1 * (y 0 + y 2) + x 2 * (y 0 + y 1 + y 2)

theorem site_merges : MergeLaw (A := fun _ : Bool => Bool) site := by
  intro f i a b
  funext j
  cases i <;> fin_cases j <;> simp [site,add_mul,mul_add]

theorem attach_merges (u : Input) : MergeLaw (A := fun _ : Unit => Fin 3) (relay u) := by
  intro f i a b
  funext j
  cases i
  fin_cases j <;> simp [relay,attach] <;> ring

theorem site_table : ∃! K : Table (fun _ : Bool => Bool) (Fin 3), site = evalTable K :=
  (merge_iff_unique_table (A:=fun _ : Bool => Bool) site).mp site_merges

theorem attach_table (u : Input) : ∃! K : Table (fun _ : Unit => Fin 3) (Fin 3),
    relay u = evalTable K :=
  (merge_iff_unique_table (A:=fun _ : Unit => Fin 3) _).mp (attach_merges u)

theorem retained (p : Input) :
    (massTotal (series p):ℝ) = SAT.W p.1.val p.2.val := by
  simp [massTotal,Fin.sum_univ_three,series,site,SAT.W]
  ring

theorem actual_report (p : Input) :
    (normalizeMass (series p) 1:ℝ) = (SAT.report p.1 p.2).val := by
  rw [normalizeMass,NNReal.coe_div,retained]
  simp [series,site,SAT.report,SAT.update,SAT.force]

theorem record_action (u p : Input) :
    attach u (series p) = series (step u p) := by
  funext j
  apply NNReal.eq
  fin_cases j <;> simp [attach,series,site,step,SAT.mult] <;> ring

theorem record_pairing (p q : Input) :
    (across (series p) (series q):ℝ) = join 1 p q := by
  simp [across,series,site,join]
  ring

theorem reverse (u : Input) (x y : Mass (Fin 3)) :
    across (attach u x) y = across x (attach u.swap y) := by
  apply NNReal.eq
  simp [across,attach]
  ring

theorem observed_reverse (u p q : Input) :
    join 1 (step u p) q = join 1 p (step u.swap q) := by
  rw [← record_pairing,← record_pairing,← record_action,← record_action,reverse]

#print axioms site_table
#print axioms attach_table
#print axioms site_merges
#print axioms attach_merges
#print axioms actual_report
#print axioms observed_reverse
end Record
end Response.SATModel.Field
