module

public import SATEnergySelectedRootRefinement
@[expose] public section

/-!
# Exact projection on a locally finite marked tree with no degree bound

For a fixed ordered bare tree and its supplied edge fields, a finite tape
has a different child count at each address. The probability law is the
literal product of the child experiments followed by local selection.
One-step leaf-bit consistency implies all finite window consistency.
This is conditional on the supplied bare tree and a compatible field
system; it does not yet construct their random law.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph

section Product
variable {I : Type} [Fintype I] [DecidableEq I] {X Y : I → Type}
    [∀ i,Fintype (X i)] [∀ i,Fintype (Y i)]

def dependentReports (p : ∀ i, Probe.Law (X i)) : Probe.Law (∀ i,X i) where
  w a := ∏ i,(p i).w (a i)
  nonneg a := prod_nonneg (fun i _ => (p i).nonneg (a i))
  total := by rw [← Fintype.prod_sum (fun i => (p i).w)]; simp only [Probe.Law.total,prod_const_one]

theorem dependentReports_avg_prod (p : ∀ i,Probe.Law (X i)) (f : ∀ i,X i → ℝ) :
    avg (dependentReports p) (fun a => ∏ i,f i (a i)) = ∏ i,avg (p i) (f i) := by
  simp only [dependentReports,avg,Fintype.prod_sum,Finset.prod_mul_distrib]

theorem dependentReports_project (p : ∀ i,Probe.Law (X i)) (f : ∀ i,X i → Y i) :
    push (dependentReports p) (fun x i => f i (x i)) = dependentReports (fun i => push (p i) (f i)) := by
  apply law_ext
  intro h
  unfold avg
  apply sum_congr rfl
  intro y _
  congr 1
  have he (x : ∀ i,X i) : (atom (fun i => f i (x i))).w y =
      ∏ i,(atom (f i (x i))).w (y i) := by
    simp [atom,prod_boole,funext_iff]
  change avg (dependentReports p) (fun a => (atom (fun i => f i (a i))).w y) = _
  simp_rw [he]
  exact dependentReports_avg_prod p (fun i x => (atom (f i x)).w (y i))
end Product

variable (degree : List ℕ → ℕ)

def BranchTape : ℕ → List ℕ → Type
  | 0,_ => Bool
  | d+1,a => Bool × ((i : Fin (degree a)) → BranchTape d (i.val::a))

instance branchTapeFinite (d : ℕ) (a : List ℕ) : Fintype (BranchTape degree d a) := by
  induction d generalizing a with
  | zero => exact inferInstanceAs (Fintype Bool)
  | succ d ih =>
    haveI (i : Fin (degree a)) : Fintype (BranchTape degree d (i.val::a)) := ih _
    exact inferInstanceAs (Fintype (Bool × ((i : Fin (degree a)) → BranchTape degree d (i.val::a))))

def branchBit : (d : ℕ) → (a : List ℕ) → BranchTape degree d a → Bool
  | 0,_,v => v
  | _+1,_,v => v.1

def eraseBranch : (d : ℕ) → (a : List ℕ) → BranchTape degree (d+1) a → BranchTape degree d a
  | 0,_,v => v.1
  | d+1,a,v => (v.1,fun i => eraseBranch d (i.val::a) (v.2 i))

theorem branchBit_erase (d : ℕ) (a : List ℕ) (v : BranchTape degree (d+1) a) :
    branchBit degree d a (eraseBranch degree d a v) = branchBit degree (d+1) a v := by
  cases d <;> rfl

def childrenBranchBit (d : ℕ) (a : List ℕ) (v : (i : Fin (degree a)) → BranchTape degree d (i.val::a))
    (i : Fin (degree a)) : Bool := branchBit degree d (i.val::a) (v i)

def branchStep (d : ℕ) (a : List ℕ) (q : ∀ i : Fin (degree a),Probe.Law (BranchTape degree d (i.val::a)))
    (ok : (Fin (degree a) → Bool) → Prop) (out : (Fin (degree a) → Bool) → Bool) :
    Probe.Law (BranchTape degree (d+1) a) :=
  push (after (dependentReports q) (keep (fun v => ok (childrenBranchBit degree d a v))))
    (fun v => (out (childrenBranchBit degree d a v),v))

theorem branchStep_erase (d : ℕ) (a : List ℕ)
    (q : ∀ i : Fin (degree a),Probe.Law (BranchTape degree (d+1) (i.val::a)))
    (ok : (Fin (degree a) → Bool) → Prop) (out : (Fin (degree a) → Bool) → Bool) :
    push (branchStep degree (d+1) a q ok out) (eraseBranch degree (d+1) a) =
      branchStep degree d a (fun i => push (q i) (eraseBranch degree d (i.val::a))) ok out := by
  let r := fun (v : (i : Fin (degree a)) → BranchTape degree (d+1) (i.val::a)) i =>
      eraseBranch degree d (i.val::a) (v i)
  let h : ((i : Fin (degree a)) → BranchTape degree d (i.val::a)) → BranchTape degree (d+1) a :=
    fun v => (out (childrenBranchBit degree d a v),v)
  let pack : ((i : Fin (degree a)) → BranchTape degree (d+1) (i.val::a)) → BranchTape degree (d+2) a :=
    fun v => (out (childrenBranchBit degree (d+1) a v),v)
  let b := fun v : (i : Fin (degree a)) → BranchTape degree d (i.val::a) =>
      ok (childrenBranchBit degree d a v)
  have hbit (v : (i : Fin (degree a)) → BranchTape degree (d+1) (i.val::a)) :
      childrenBranchBit degree d a (r v) = childrenBranchBit degree (d+1) a v :=
    funext (fun i => branchBit_erase degree d (i.val::a) (v i))
  have hf : (fun v => eraseBranch degree (d+1) a (pack v)) = fun v => h (r v) := by
    funext v
    change (out (childrenBranchBit degree (d+1) a v),r v) = _
    unfold h
    rw [hbit]
  have hb : (fun v : (i : Fin (degree a)) → BranchTape degree (d+1) (i.val::a) =>
      ok (childrenBranchBit degree (d+1) a v)) = fun v => b (r v) := by
    funext v
    unfold b
    rw [hbit]
  have hPush (T : Probe.Law ((i : Fin (degree a)) → BranchTape degree (d+1) (i.val::a))) :
      push (push T pack) (eraseBranch degree (d+1) a) = push (push T r) h := by
    apply law_ext
    intro f
    rw [avg_push,avg_push,avg_push,avg_push]
    apply congrArg (avg T)
    funext v
    exact congrArg f (congrFun hf v)
  change push (push (after (dependentReports q) (keep (fun v => ok (childrenBranchBit degree (d+1) a v)))) pack)
    (eraseBranch degree (d+1) a) = push
      (after (dependentReports (fun i => push (q i) (eraseBranch degree d (i.val::a)))) (keep b)) h
  rw [hPush,hb,select_push]
  rw [show push (dependentReports q) r = _ from dependentReports_project q
    (fun i => eraseBranch degree d (i.val::a))]

variable (base : List ℕ → Probe.Law Bool)
    (ok : (a : List ℕ) → (Fin (degree a) → Bool) → Prop)
    (out : (a : List ℕ) → (Fin (degree a) → Bool) → Bool)

def variableMark : (d : ℕ) → (a : List ℕ) → Probe.Law (BranchTape degree d a)
  | 0,a => base a
  | d+1,a => branchStep degree d a (fun i => variableMark d (i.val::a)) (ok a) (out a)

theorem variableMark_projective
    (compatible : ∀ a, push (variableMark degree base ok out 1 a) (eraseBranch degree 0 a) = base a) :
    ∀ d a, push (variableMark degree base ok out (d+1) a) (eraseBranch degree d a) =
      variableMark degree base ok out d a := by
  intro d
  induction d with
  | zero => exact compatible
  | succ d ih =>
    intro a
    change push (branchStep degree (d+1) a (fun i => variableMark degree base ok out (d+1) (i.val::a))
      (ok a) (out a)) (eraseBranch degree (d+1) a) = _
    rw [branchStep_erase]
    simp_rw [ih]
    rfl

#print axioms dependentReports_project
#print axioms branchStep_erase
#print axioms variableMark_projective
end Response.SATModel.EnergyBridge
