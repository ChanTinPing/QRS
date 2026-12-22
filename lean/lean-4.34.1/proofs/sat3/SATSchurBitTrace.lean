module

public import SATSchurBitPack
public import SATNullSchurCertificate
public meta import SATSchurBitPack
@[expose] public section

/-! Each split is an equality of natural numbers checked by the kernel.
The metaprogram selects the width and proposes intermediate values. -/
namespace Response.SATSign.SchurBits

theorem leaf (d w n m a b x : ℕ) (h : positive w n m a b x = true) :
    check d w n m a b x = true := by
  cases d <;> simp [check,h]

theorem pair (d w n m a b x l r : ℕ)
    (hl : child true w n m a b x = l) (hr : child false w n m a b x = r)
    (hlc : check d w m n b a l = true) (hrc : check d w m n b a r = true) :
    check (d+1) w n m a b x = true := by
  simp [check,hl,hr,hlc,hrc]

theorem certify (d n m : ℕ) (row : SchurNullNodeRow) (three : Bool)
    (t : SchurIntTable) (c : List (List ℤ)) (w x : ℕ)
    (ht : nullSchurChartTable row three = t) (hc : nullSchurControlTable n m t = c)
    (hf : t.fits n m = true) (hw : 0 < w) (hr : ready w n m c = true)
    (hp : pack w m c = x) (h : check d w n m (m+1) 1 x = true) :
    NullSchurNodeCheck d n m row three := by
  dsimp only [NullSchurNodeCheck]
  rw [ht,hc]
  subst x
  exact ⟨hf,sound hw (row_layout n m) (ready_matches hr) h⟩

end Response.SATSign.SchurBits
end

public meta section
namespace Response.SATSign.SchurBits

open Lean Meta Elab Tactic

def width (cs : List (List ℤ)) : ℕ :=
  2 + cs.foldl (fun z row => row.foldl (fun p c => max p c.natAbs.log2) z) 0

private def verifySplit (left : Bool) (w n m a b x z : ℕ) : MetaM Expr := do
  let lhs := mkAppN (mkConst ``child) #[toExpr left,mkNatLit w,mkNatLit n,mkNatLit m,
    mkNatLit a,mkNatLit b,mkNatLit x]
  mkAuxTheorem (← mkEq lhs (mkNatLit z)) (← mkEqRefl (mkNatLit z))

def traceCheck (d w n m a b x : ℕ) : MetaM Expr := do
  let args := #[mkNatLit w,mkNatLit n,mkNatLit m,mkNatLit a,mkNatLit b,mkNatLit x]
  if positive w n m a b x then
    return mkAppN (mkConst ``leaf) (#[mkNatLit d] ++ args ++ #[← mkEqRefl (toExpr true)])
  else
    match d with
    | 0 => throwError "negative control at the prescribed subdivision depth"
    | k+1 =>
      let l := child true w n m a b x
      let r := child false w n m a b x
      let hl ← verifySplit true w n m a b x l
      let hr ← verifySplit false w n m a b x r
      let lh ← traceCheck k w m n b a l
      let rh ← traceCheck k w m n b a r
      return mkAppN (mkConst ``pair)
        (#[mkNatLit k] ++ args ++ #[mkNatLit l,mkNatLit r,hl,hr,lh,rh])

elab "schur_packed_certificate" : tactic => withMainContext do
  let goal ← getMainGoal
  let t ← goal.getType
  let args := t.getAppArgs
  unless t.getAppFn.isConstOf ``NullSchurNodeCheck && args.size = 5 do
    throwError "expected a NullSchurNodeCheck goal"
  let d ← unsafe evalExpr ℕ (mkConst ``Nat) args[0]!
  let n ← unsafe evalExpr ℕ (mkConst ``Nat) args[1]!
  let m ← unsafe evalExpr ℕ (mkConst ``Nat) args[2]!
  let t ← unsafe schurChartTableProof args[3]! args[4]!
  unless t.value.fits n m do throwError "chart exceeds the given dimensions"
  let c ← schurControlTableProof n m t.value t.literal
  let w := width c.value
  unless ready w n m c.value do throwError "invalid dimensions or insufficient width"
  let x := pack w m c.value
  let h ← traceCheck d w n m (m+1) 1 x
  let p ← mkAuxTheorem (← mkEq (mkApp3 (mkConst ``pack) (mkNatLit w) (mkNatLit m) c.literal)
      (mkNatLit x)) (← mkEqRefl (mkNatLit x))
  let truth ← mkEqRefl (toExpr true)
  let pos := mkApp (mkConst ``Nat.zero_lt_succ) (mkNatLit (w-1))
  goal.assign (mkAppN (mkConst ``certify)
    (args ++ #[t.literal,c.literal,mkNatLit w,mkNatLit x,t.proof,c.proof,truth,pos,truth,p,h]))
  replaceMainGoal []

end Response.SATSign.SchurBits
end
