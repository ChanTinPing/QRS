module

public import SATNullSchurPolynomialCheck
public import SATNullSchurEvalTrace
public meta import SATNullSchurPolynomialCheck
public meta import SATNullSchurEvalTrace
@[expose] public section

/-! Check each pass of the Bernstein conversion on materialized integer tables. -/

namespace Response.SATSign

theorem control_from_trace (n m : ℕ) (tab : SchurIntTable)
    (wn wm rows cols controls : List (List ℤ))
    (hwn : nullSchurControlWeights n=wn) (hwm : nullSchurControlWeights m=wm)
    (hr : nullSchurControlRows n m wm tab.coeff=rows)
    (hc : nullSchurControlRows m n wn (fun i j=>nullRectCoeff rows j i)=cols)
    (ht : nullSchurTranspose n m cols=controls) : nullSchurControlTable n m tab=controls := by
  dsimp only [nullSchurControlTable]
  rw [hwn,hwm,hr,hc,ht]

theorem matrix_nil (f : Fin 0→List ℤ) : List.ofFn f=[] := List.ofFn_zero

theorem matrix_cons (n : ℕ) (f : Fin (n+1)→List ℤ) (row : List ℤ) (rest : List (List ℤ))
    (hRow : f 0=row) (hRest : (List.ofFn fun i=>f i.succ)=rest) : List.ofFn f=row::rest := by
  rw [List.ofFn_succ,hRow,hRest]

end Response.SATSign
end

public meta section
namespace Response.SATSign

open Lean Meta Elab Tactic

private def matrixProof (f : Expr) : List (List ℤ) → MetaM (Expr × Expr)
  | [] => return (toExpr ([] : List (List ℤ)),mkApp (mkConst ``matrix_nil) f)
  | row::rest => do
    let n := mkNatLit rest.length
    let next := mkApp2 (mkConst ``Fin.succ) n (mkBVar 0)
    let fRest := mkLambda `i .default (mkApp (mkConst ``Fin) n) (mkApp f next)
    let (restLit,hRest) ← matrixProof fRest rest
    let rowLit := toExpr row
    let rowType := mkApp (mkConst ``List [0]) (mkConst ``Int)
    let matrix := mkApp3 (mkConst ``List.cons [0]) rowType rowLit restLit
    -- Check this conversion in its own kernel invocation. In particular the
    -- reduction cache for a dot product need not outlive the current row.
    let zero := mkApp3 (mkConst ``Fin.mk) (mkNatLit (rest.length+1)) (mkNatLit 0)
      (mkApp (mkConst ``Nat.zero_lt_succ) n)
    let hRow ← mkAuxTheorem (← mkEq (mkApp f zero) rowLit) (← mkEqRefl rowLit)
    let proof := mkAppN (mkConst ``matrix_cons) #[n,f,rowLit,restLit,hRow,hRest]
    return (matrix,proof)

private def checkMatrix (op : Expr) (value : List (List ℤ)) : MetaM (Expr × Expr) := do
  let some body ← unfoldDefinition? op | throwError "expected a materialized control matrix operation"
  let body := body.headBeta
  unless body.getAppFn.isConstOf ``List.ofFn do
    throwError "expected a control matrix described by its rows"
  matrixProof body.getAppArgs.back! value

def schurControlTableProof (n m : ℕ) (tab : SchurIntTable) (tabLit : Expr) :
    MetaM (SchurCheckedValue (List (List ℤ))) := do
  let wn := nullSchurControlWeights n
  let wm := nullSchurControlWeights m
  let rows := nullSchurControlRows n m wm tab.coeff
  let cols := nullSchurControlRows m n wn (fun i j=>nullRectCoeff rows j i)
  let controls := nullSchurTranspose n m cols
  let hn := mkNatLit n
  let hm := mkNatLit m
  let (wnLit,hwn) ← checkMatrix (mkApp (mkConst ``nullSchurControlWeights) hn) wn
  let (wmLit,hwm) ← checkMatrix (mkApp (mkConst ``nullSchurControlWeights) hm) wm
  let read := mkApp (mkConst ``SchurIntTable.coeff) tabLit
  let (rowsLit,hr) ← checkMatrix (mkAppN (mkConst ``nullSchurControlRows) #[hn,hm,wmLit,read]) rows
  let readCols := mkLambda `i .default (mkConst ``Nat) <|
    mkLambda `j .default (mkConst ``Nat) <|
      mkApp3 (mkConst ``nullRectCoeff) rowsLit (mkBVar 0) (mkBVar 1)
  let (colsLit,hc) ← checkMatrix (mkAppN (mkConst ``nullSchurControlRows) #[hm,hn,wnLit,readCols]) cols
  let (controlLit,ht) ← checkMatrix (mkApp3 (mkConst ``nullSchurTranspose) hn hm colsLit) controls
  let args := #[hn,hm,tabLit,wnLit,wmLit,rowsLit,colsLit,controlLit,hwn,hwm,hr,hc,ht]
  return ⟨controls,controlLit,mkAppN (mkConst ``control_from_trace) args⟩

/-- The table passes are computed independently. Reflexivity checks each pass
on the concrete input from the preceding equality. -/
elab "schur_control_trace" : tactic => withMainContext do
  let goal ← getMainGoal
  let some (_, lhs, _) := (← goal.getType).eq? | throwError "expected a control table equality"
  let args := lhs.getAppArgs
  unless lhs.getAppFn.isConstOf ``nullSchurControlTable && args.size=3 do
    throwError "expected `nullSchurControlTable` on the left of the equality"
  let n ← unsafe evalExpr ℕ (mkConst ``Nat) args[0]!
  let m ← unsafe evalExpr ℕ (mkConst ``Nat) args[1]!
  let tab ← unsafe evalExpr SchurIntTable (mkConst ``SchurIntTable) args[2]!
  let trace ← schurControlTableProof n m tab args[2]!
  goal.assign trace.proof
  replaceMainGoal []

end Response.SATSign
end
