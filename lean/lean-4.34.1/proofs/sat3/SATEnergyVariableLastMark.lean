module

public import SATEnergyActualVariablePort
public import SATEnergyUnbiasedEdgeConditional
@[expose] public section

/-! The countable variable word's last physical socket is exactly the
same signed report as the genuine deleted-edge read. This proves the
warning orientations and the location of the remaining two clause
positions, not merely equality of one-bit marginals. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter
namespace Response.SATModel.EnergyBridge

theorem variablePortBare_append_last (p : WholeStar) (e : WholeClauseHalf) :
    variablePortBare true p.1.1 (appendOpposite p e)=appendedOppositeEdgeBare (p,e) := by
  rcases p with ⟨⟨k,a⟩,r⟩
  have hlt : k<k+1 := Nat.lt_succ_self k
  have hi : Fin.removeNth (α:=fun _ : Fin (k+1)=>WholeClauseHalf) (Fin.last k)
      (Fin.lastCases (motive:=fun _=>WholeClauseHalf) e a)=a := by
    rw [Fin.removeNth_last]
    funext i
    change Fin.lastCases e a i.castSucc=a i
    rw [Fin.lastCases_castSucc]
  simp [variablePortBare,appendedOppositeEdgeBare,appendOpposite,originalSignArm,
    removeClausePort,rawClauseAt,pickCounted,hlt]
  refine ⟨congrArg (fun x => gatherStar (r,⟨k,x⟩)) hi,?_⟩
  exact Fin.lastCases_last (n:=k) (motive:=fun _=>WholeClauseHalf) (last:=e) (cast:=a)

theorem decodeActualChildren_root_warning (p : WholeHalf) (r : MarkedPath) (c : PhysicalChildIndex p) :
    rootWarning (decodeActualChildren p r c)=warningRead r [physicalChildAddress p c] := by
  exact shiftedHalf_warning p r _ []

theorem append_earlierArmSafe (p : WholeStar) (e : WholeClauseHalf) (r : MarkedPath) (s : Bool) :
    previousArmSafe s (if s then some p.1.1 else none) (appendOpposite p e,r) ↔
      rootArmCodesSafe (gatherStar p) s (childCodesAt _ 0 (restrictKeptReports p e (decodeActualChildren (gatherStar (appendOpposite p e)) r))) := by
  let q := gatherStar (appendOpposite p e)
  have hTag (j : Fin (actualArm (gatherStar p) s).1) (b : Bool) :
      [] ∈ childCodesAt _ 0 (restrictKeptReports p e (decodeActualChildren q r)) ⟨s,j,b⟩ ↔
        warningRead r [(s,j.val,b)]=true := by
    have he := decodeActualChildren_root_warning q r (extendKeptChild p e ⟨s,j,b⟩)
    rw [extendKeptChild_address] at he
    change _=warningRead r [(s,j.val,b)] at he
    rw [← he]
    change [] ∈ (decodeActualChildren q r (extendKeptChild p e ⟨s,j,b⟩) 0).2 ↔
      decide ([] ∈ (decodeActualChildren q r (extendKeptChild p e ⟨s,j,b⟩) 0).2)=true
    simp only [decide_eq_true_eq]
  have hAnd (x y : Bool) : (x && y)=false ↔ ¬(x=true ∧ y=true) := by cases x <;> cases y <;> simp
  have hj (j : Fin (actualArm (gatherStar p) s).1) :
      namedRootClauseHit s j.val r=false ↔
      ¬ ([] ∈ childCodesAt _ 0 (restrictKeptReports p e (decodeActualChildren q r)) ⟨s,j,false⟩ ∧
        [] ∈ childCodesAt _ 0 (restrictKeptReports p e (decodeActualChildren q r)) ⟨s,j,true⟩) := by
    rw [hTag,hTag]
    exact hAnd _ _
  rw [rootArmCodesSafe]
  constructor
  · intro h j
    apply (hj j).mp
    apply h j.val
    · cases s
      · exact j.isLt
      · exact Nat.lt_succ_of_lt j.isLt
    · cases s
      · exact Option.some_ne_none _
      · intro hEq
        exact (ne_of_lt j.isLt) (Option.some.inj hEq)
  · intro h j hD hNe
    have hl : j<(actualArm (gatherStar p) s).1 := by
      cases s
      · exact hD
      · change j < p.1.1+1 at hD
        have hneq : j≠p.1.1 := fun e=>hNe (congrArg some e)
        change j<p.1.1
        omega
    exact (hj ⟨j,hl⟩).mpr (h ⟨j,hl⟩)

theorem variablePortBits_append_last (p : WholeStar) (e : WholeClauseHalf) (r : MarkedPath) :
    variablePortBits true p.1.1 (appendOpposite p e,r) = literalEdgeBits
      (appendedOppositeEdgeBare (p,e),literalAppendedEdgeTriple p e r) := by
  let q := gatherStar (appendOpposite p e)
  let R := restrictKeptReports p e (decodeActualChildren q r)
  apply Prod.ext
  · change decide (¬ previousArmSafe false none (appendOpposite p e,r) ∧
        previousArmSafe true (some p.1.1) (appendOpposite p e,r)) =
      rootWarning (assembledHalf (gatherStar p.swap) (swapStarChildReports p R))
    have h0 := append_earlierArmSafe p e r false
    have h1 := append_earlierArmSafe p e r true
    simp only [Bool.false_eq_true,ite_false] at h0
    simp only [ite_true] at h1
    rw [h0,h1]
    simp only [rootWarning,assembledRoot_read,assembledWarning,swapStarArm_safe,Bool.not_true,Bool.not_false]
    rfl
  · change namedRootClauseHit true p.1.1 r =
      (rootWarning (decodeActualChildren q r (appendedChildAt p e false)) &&
        rootWarning (decodeActualChildren q r (appendedChildAt p e true)))
    rw [decodeActualChildren_root_warning,decodeActualChildren_root_warning]
    rfl

theorem variablePortSymbol_append_last (d : ℕ) (p : WholeStar) (e : WholeClauseHalf) (r : MarkedPath) :
    variablePortSymbol d true p.1.1 (appendOpposite p e,r) =
      signedActualEdgeReport d
        ((appendedOppositeEdgeBare (p,e),literalAppendedEdgeTriple p e r),true) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · funext k
      change literalEdgeBareRead k.val (variablePortBare true p.1.1 (appendOpposite p e),r,r,r)=_
      rw [variablePortBare_append_last]
      rfl
    · exact variablePortBits_append_last p e r

#print axioms variablePortSymbol_append_last
end Response.SATModel.EnergyBridge
