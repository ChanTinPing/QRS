module

public import SATNullSchurPolynomialTable
public import Lean.Elab.Tactic
public meta import SATNullSchurPolynomialTable
public meta import SATNullSchurNodeData
public meta import Lean.Elab.Tactic
@[expose] public section

/-! Stage the normalization of a Schur chart table at its arithmetic nodes.
Each node supplies an equality whose arithmetic is checked by the Lean kernel. -/

namespace Response.SATSign.DotChunk

inductive SchurChartExpr where
  | natural : ℕ → SchurChartExpr
  | integer : ℤ → SchurChartExpr
  | s | x
  | add : SchurChartExpr → SchurChartExpr → SchurChartExpr
  | sub : SchurChartExpr → SchurChartExpr → SchurChartExpr
  | mul : SchurChartExpr → SchurChartExpr → SchurChartExpr
  | pow : SchurChartExpr → ℕ → SchurChartExpr

instance : NatCast SchurChartExpr := ⟨.natural⟩
instance : IntCast SchurChartExpr := ⟨.integer⟩
instance : Add SchurChartExpr := ⟨.add⟩
instance : Sub SchurChartExpr := ⟨.sub⟩
instance : Mul SchurChartExpr := ⟨.mul⟩
instance : Pow SchurChartExpr ℕ := ⟨.pow⟩

def SchurChartExpr.table : SchurChartExpr → SchurIntTable
  | .natural n => n
  | .integer n => n
  | .s => ⟨[[],[1]]⟩
  | .x => ⟨[[0,1]]⟩
  | .add a b => a.table+b.table
  | .sub a b => a.table-b.table
  | .mul a b => a.table*b.table
  | .pow a n => a.table^n

def nullSchurChartExpr (row : SchurNullNodeRow) (three : Bool) : SchurChartExpr :=
  nullSchurChartPolynomial row three .s .x

private theorem schurTable_eq (row : SchurNullNodeRow) (three : Bool) :
    (nullSchurChartExpr row three).table=nullSchurChartTable row three := by
  unfold nullSchurChartExpr nullSchurChartTable
  rw [nullSchurChartPolynomial_eval SchurChartExpr.table (fun _=>rfl) (fun _=>rfl)
    (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)]
  rfl

theorem add_step (a b : SchurChartExpr) (u v w : SchurIntTable)
    (hu : a.table=u) (hv : b.table=v) (hw : u+v=w) : (.add a b : SchurChartExpr).table=w := by
  simpa only [SchurChartExpr.table,hu,hv] using hw

theorem sub_step (a b : SchurChartExpr) (u v w : SchurIntTable)
    (hu : a.table=u) (hv : b.table=v) (hw : u-v=w) : (.sub a b : SchurChartExpr).table=w := by
  simpa only [SchurChartExpr.table,hu,hv] using hw

theorem mul_step (a b : SchurChartExpr) (u v w : SchurIntTable)
    (hu : a.table=u) (hv : b.table=v) (hw : u*v=w) : (.mul a b : SchurChartExpr).table=w := by
  simpa only [SchurChartExpr.table,hu,hv] using hw

theorem pow_step (a : SchurChartExpr) (u v w : SchurIntTable) (n : ℕ)
    (hu : a.table=u) (hv : (.pow a n : SchurChartExpr).table=v) (hw : v*u=w) :
    (.pow a (n+1) : SchurChartExpr).table=w := by
  change a.table^n=v at hv
  change a.table^n*a.table=w
  rw [hv,hu,hw]

theorem chart_from_trace (row : SchurNullNodeRow) (three : Bool) (e : SchurChartExpr)
    (t : SchurIntTable) (hExpr : nullSchurChartExpr row three=e) (hEval : e.table=t) :
    nullSchurChartTable row three=t := by
  rw [← schurTable_eq, hExpr, hEval]

open Lean

structure SchurCheckedValue (A : Type) where
  value : A
  literal : Expr
  proof : Expr

end Response.SATSign.DotChunk
end

public meta section
namespace Response.SATSign.DotChunk

open Lean Meta Elab Tactic

deriving instance BEq, Hashable for SchurChartExpr

private def quoteTable (t : SchurIntTable) : Expr :=
  mkApp (mkConst ``SchurIntTable.mk) (toExpr t.rows)

private structure TableTrace where
  tree : Expr
  value : SchurIntTable
  literal : Expr
  proof : Expr

private def TableTrace.leaf (tree : Expr) (value : SchurIntTable) : MetaM TableTrace := do
  let literal := quoteTable value
  return ⟨tree,value,literal,← mkEqRefl literal⟩

private def TableTrace.step (treeKind proofKind arithmetic : Name) (op : SchurIntTable→SchurIntTable→SchurIntTable)
    (a b : TableTrace) : MetaM TableTrace := do
  let value := op a.value b.value
  let literal := quoteTable value
  let lhs ← mkAppM arithmetic #[a.literal,b.literal]
  let checked ← mkAuxTheorem (← mkEq lhs literal) (← mkEqRefl literal)
  let h := mkAppN (mkConst proofKind)
    #[a.tree,b.tree,a.literal,b.literal,literal,a.proof,b.proof,checked]
  return ⟨mkApp2 (mkConst treeKind) a.tree b.tree,value,literal,h⟩

private def TableTrace.power (a : TableTrace) : ℕ → MetaM TableTrace
  | 0 => TableTrace.leaf (mkApp2 (mkConst ``SchurChartExpr.pow) a.tree (mkNatLit 0)) (1:ℕ)
  | n+1 => do
    let b ← a.power n
    let value := b.value*a.value
    let literal := quoteTable value
    let lhs ← mkAppM ``HMul.hMul #[b.literal,a.literal]
    let checked ← mkAuxTheorem (← mkEq lhs literal) (← mkEqRefl literal)
    let h := mkAppN (mkConst ``pow_step)
      #[a.tree,a.literal,b.literal,literal,mkNatLit n,a.proof,b.proof,checked]
    return ⟨mkApp2 (mkConst ``SchurChartExpr.pow) a.tree (mkNatLit (n+1)),value,literal,h⟩

private def chartTrace (memo : IO.Ref (Std.HashMap SchurChartExpr TableTrace))
    (e : SchurChartExpr) : MetaM TableTrace := do
  if let some checked := (← memo.get)[e]? then
    return checked
  let trace ← match e with
    | .natural n => TableTrace.leaf (mkApp (mkConst ``SchurChartExpr.natural) (mkNatLit n)) n
    | .integer n => TableTrace.leaf (mkApp (mkConst ``SchurChartExpr.integer) (toExpr n)) n
    | .s => TableTrace.leaf (mkConst ``SchurChartExpr.s) ⟨[[],[1]]⟩
    | .x => TableTrace.leaf (mkConst ``SchurChartExpr.x) ⟨[[0,1]]⟩
    | .add a b => do
      TableTrace.step ``SchurChartExpr.add ``add_step ``HAdd.hAdd (·+·) (← chartTrace memo a) (← chartTrace memo b)
    | .sub a b => do
      TableTrace.step ``SchurChartExpr.sub ``sub_step ``HSub.hSub (·-·) (← chartTrace memo a) (← chartTrace memo b)
    | .mul a b => do
      TableTrace.step ``SchurChartExpr.mul ``mul_step ``HMul.hMul (·*·) (← chartTrace memo a) (← chartTrace memo b)
    | .pow a n => do
      (← chartTrace memo a).power n
  memo.modify (·.insert e trace)
  return trace

/-- Generate a table value and its proof of equality to the actual chart table. -/
unsafe def schurChartTableProof (row three : Expr) : MetaM (SchurCheckedValue SchurIntTable) := do
  let expr := mkApp2 (mkConst ``nullSchurChartExpr) row three
  let tree ← evalExpr SchurChartExpr (mkConst ``SchurChartExpr) expr
  let trace ← chartTrace (← IO.mkRef ∅) tree
  let proof := mkAppN (mkConst ``chart_from_trace)
    #[row, three, trace.tree, trace.literal, ← mkEqRefl trace.tree, trace.proof]
  return ⟨trace.value,trace.literal,proof⟩

/-- Prove equality of a concrete Schur chart table with a literal table.
The evaluator proposes node values. The generated proof uses reflexivity
on each fixed integer operation, checked with its input tables substituted. -/
elab "dot_chunk_schur_table_trace" : tactic => withMainContext do
  let goal ← getMainGoal
  let some (_, lhs, _) := (← goal.getType).eq? | throwError "expected a table equality"
  let args := lhs.getAppArgs
  unless lhs.getAppFn.isConstOf ``nullSchurChartTable && args.size=2 do
    throwError "expected `nullSchurChartTable` on the left of the equality"
  let trace ← unsafe schurChartTableProof args[0]! args[1]!
  goal.assign trace.proof
  replaceMainGoal []

end Response.SATSign.DotChunk
end
