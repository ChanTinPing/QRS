module

public import SATEnergyActualVariableWordLaw
@[expose] public section

/-! At one fixed real bare variable centre, the ordinary depth-zero word
shows exactly the ordered local clause-hit bits. This is a shallow finite
table identity: neither a complete bare-shape decoder nor a conditional
distribution theorem is needed here. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter Response.SATModel.CensusReturn
namespace Response.SATModel.EnergyBridge

def nativeLocalHit (w : RootVariableWorld) (s : Bool) (j : ℕ) : Bool :=
  if j<(originalSignArm w.1 s).1 then namedRootClauseHit s j w.2 else false

def zeroNativeWordAtHit (w : CountedReport (SignedLiteralEdgeReport 0)) (i : ℕ) : Bool :=
  if h : i<w.1 then (w.2 ⟨i,h⟩).2.2.2 else false

theorem actualVariableDepthZero_port_hit (p : WholeStar) (r : MarkedPath)
    (s : Bool) (j : Fin (originalSignArm p s).1) :
    zeroNativeWordAtHit (actualVariableSignedWord 0 (p,r))
      ((if s then p.2.1 else 0)+j.val) = namedRootClauseHit s j.val r := by
  cases s
  · have hj : j.val<p.2.1+p.1.1 := j.isLt.trans_le (Nat.le_add_right _ _)
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    change (if h : j.val<(actualVariableSignedWord 0 (p,r)).1 then
      ((actualVariableSignedWord 0 (p,r)).2 ⟨j.val,h⟩).2.2.2 else false)=_
    rw [dite_eq_left (show j.val<(actualVariableSignedWord 0 (p,r)).1 from hj)]
    change ((Fin.addCases (motive:=fun _=>SignedLiteralEdgeReport 0)
      (fun i : Fin p.2.1=>(false,(variablePortSymbol 0 false i.val (p,r)).2))
      (fun i : Fin p.1.1=>(true,(variablePortSymbol 0 true i.val (p,r)).2))) (Fin.castAdd p.1.1 (⟨j.val,j.isLt⟩ : Fin p.2.1))).2.2.2=_
    rw [Fin.addCases_left]
    rfl
  · have hj : p.2.1+j.val<p.2.1+p.1.1 := Nat.add_lt_add_left j.isLt _
    change (if h : p.2.1+j.val<(actualVariableSignedWord 0 (p,r)).1 then
      ((actualVariableSignedWord 0 (p,r)).2 ⟨p.2.1+j.val,h⟩).2.2.2 else false)=_
    rw [dite_eq_left (show p.2.1+j.val<(actualVariableSignedWord 0 (p,r)).1 from hj)]
    change ((Fin.addCases (motive:=fun _=>SignedLiteralEdgeReport 0)
      (fun i : Fin p.2.1=>(false,(variablePortSymbol 0 false i.val (p,r)).2))
      (fun i : Fin p.1.1=>(true,(variablePortSymbol 0 true i.val (p,r)).2))) (Fin.natAdd p.2.1 (⟨j.val,j.isLt⟩ : Fin p.1.1))).2.2.2=_
    rw [Fin.addCases_right]
    rfl

theorem actualVariableDepthZero_eq_iff_localHit (p : WholeStar) (r₁ r₂ : MarkedPath) :
    actualVariableSignedWord 0 (p,r₁)=actualVariableSignedWord 0 (p,r₂) ↔
      ∀ s : Bool,∀ j : ℕ,nativeLocalHit (p,r₁) s j=nativeLocalHit (p,r₂) s j := by
  constructor
  · intro h s j
    by_cases hj : j<(originalSignArm p s).1
    · simp only [nativeLocalHit,ite_eq_left hj]
      have g := congrArg (fun w=>zeroNativeWordAtHit w ((if s then p.2.1 else 0)+j)) h
      exact (actualVariableDepthZero_port_hit p r₁ s ⟨j,hj⟩).symm.trans
        (g.trans (actualVariableDepthZero_port_hit p r₂ s ⟨j,hj⟩))
    · simp only [nativeLocalHit,ite_eq_right hj]
  · intro h
    have hHit (s : Bool) (j : ℕ) (hj : j<(originalSignArm p s).1) :
        namedRootClauseHit s j r₁=namedRootClauseHit s j r₂ := by
      simpa only [nativeLocalHit,ite_eq_left hj] using h s j
    have hSafe (s : Bool) (skip : Option ℕ) :
        previousArmSafe s skip (p,r₁)↔previousArmSafe s skip (p,r₂) := by
      constructor
      · intro u j hj hskip
        exact (hHit s j hj).symm.trans (u j hj hskip)
      · intro u j hj hskip
        exact (hHit s j hj).trans (u j hj hskip)
    have he (s : Bool) (j : Fin (originalSignArm p s).1) :
        variablePortSymbol 0 s j.val (p,r₁)=variablePortSymbol 0 s j.val (p,r₂) := by
      refine Prod.ext rfl ?_
      refine Prod.ext rfl ?_
      change variablePortBits s j.val (p,r₁) = variablePortBits s j.val (p,r₂)
      unfold variablePortBits
      rw [hSafe,hSafe,hHit s j.val j.isLt]
    have hW (s : Bool) : actualVariableArmWord 0 s (p,r₁)=actualVariableArmWord 0 s (p,r₂) := by
      unfold actualVariableArmWord
      congr 1
      funext j
      exact congrArg Prod.snd (he s j)
    unfold actualVariableSignedWord
    rw [hW false,hW true]

#print axioms actualVariableDepthZero_port_hit
#print axioms actualVariableDepthZero_eq_iff_localHit
end Response.SATModel.EnergyBridge
