module

public import SATEnergyFullVariableWordReflection
public import SATEnergyFixedWindowGrowBits
public import SATEnergyFixedWindowCharge
@[expose] public section

/-! Read a variable from either entrance sign without changing its
ordered physical arms. Only the order of the two blocks is exchanged. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

open ReverseReport CensusReturn

def roster (s : Bool) (d : ℕ) (v : RootVariableWorld) :=
  joinSignedWords (actualVariableArmWord d (!s) v) (actualVariableArmWord d s v)
def lengthR (s : Bool) (v : RootVariableWorld) :=
  (originalSignArm v.1 (!s)).1 + (originalSignArm v.1 s).1

def namedR (s : Bool) (d : ℕ) :=
  readNamedPhysicalPort (roster s d) (defaultWordPort (defaultSignedEdge d))

theorem namedR_m (s : Bool) (d : ℕ) : Measurable (namedR s d) := by
  let _ : Nonempty (LiteralEdgeReport d) := ⟨(defaultSignedEdge d).2⟩
  exact readNamedPhysicalPort_measurable (joinSignedWords_measurable.comp
    ((actualVariableArmWord_measurable d (!s)).prodMk (actualVariableArmWord_measurable d s))) _

theorem namedR_live (s : Bool) (d : ℕ) (v : RootVariableWorld) (j : Fin (lengthR s v)) :
    namedR s d (v,j.val) = ⟨roster s d v,j⟩ := by
  have hl : j.val < (roster s d v).1 := j.isLt
  simp only [namedR,readNamedPhysicalPort,dite_eq_left hl]
  rfl

theorem namedR_l (s : Bool) (d : ℕ) (v : RootVariableWorld)
    (j : Fin (originalSignArm v.1 (!s)).1) :
    atPortLabel (namedR s d (v,j.val)) = (false,(variablePortSymbol d (!s) j.val v).2) := by
  have e := namedR_live s d v (Fin.castAdd (originalSignArm v.1 s).1 j)
  refine (congrArg atPortLabel e).trans ?_
  exact Fin.addCases_left (motive:=fun _ => SignedLiteralEdgeReport d)
    (left:=fun i : Fin (originalSignArm v.1 (!s)).1 => (false,(variablePortSymbol d (!s) i.val v).2))
    (right:=fun i : Fin (originalSignArm v.1 s).1 => (true,(variablePortSymbol d s i.val v).2)) j

theorem namedR_r (s : Bool) (d : ℕ) (v : RootVariableWorld)
    (j : Fin (originalSignArm v.1 s).1) :
    atPortLabel (namedR s d (v,(originalSignArm v.1 (!s)).1+j.val)) =
      (true,(variablePortSymbol d s j.val v).2) := by
  have e := namedR_live s d v (Fin.natAdd (originalSignArm v.1 (!s)).1 j)
  refine (congrArg atPortLabel e).trans ?_
  exact Fin.addCases_right (motive:=fun _ => SignedLiteralEdgeReport d)
    (left:=fun i : Fin (originalSignArm v.1 (!s)).1 => (false,(variablePortSymbol d (!s) i.val v).2))
    (right:=fun i : Fin (originalSignArm v.1 s).1 => (true,(variablePortSymbol d s i.val v).2)) j

def streamR (s : Bool) (v : RootVariableWorld) (j : ℕ) : SignedLiteralStream :=
  ⟨fun d => atPortLabel (namedR s d (v,j)),by
    intro i k h
    dsimp only
    let n := (originalSignArm v.1 (!s)).1
    let m := (originalSignArm v.1 s).1
    by_cases hl : j < n
    · rw [namedR_l s k v ⟨j,hl⟩,namedR_l s i v ⟨j,hl⟩]
      rfl
    by_cases hr : j < n+m
    · let a : Fin m := ⟨j-n,by omega⟩
      have hj : j = (originalSignArm v.1 (!s)).1+a.val := by change j=n+(j-n); omega
      rw [hj,namedR_r s k v a,namedR_r s i v a]
      rfl
    have he (d : ℕ) : namedR s d (v,j) = defaultWordPort (defaultSignedEdge d) := by
      have hn : ¬ j < (roster s d v).1 := hr
      simp only [namedR,readNamedPhysicalPort,dite_eq_right hn]
    rw [he,he]
    rfl⟩

theorem streamR_m (s : Bool) (j : ℕ) : Measurable (fun v => streamR s v j) :=
  (Measurable.of_eval fun d =>
    (measurable_of_countable (atPortLabel (X:=SignedLiteralEdgeReport d))).comp
     ((namedR_m s d).comp (measurable_id.prodMk measurable_const))).subtype_mk

theorem namedR_swap (d : ℕ) (p : WholeStar) (r : ChildHistoryFamily (gatherStar p)) (j : ℕ) :
    namedR false d ((p.swap,assembledHalf _ (swapStarChildReports p r)),j) =
      actualVariableNamedRead d ((p,assembledHalf _ r),j) := by
  let u : RootVariableWorld := (p.swap,assembledHalf _ (swapStarChildReports p r))
  let v : RootVariableWorld := (p,assembledHalf _ r)
  have e : roster false d u = actualVariableSignedWord d v := by
    have h := congrArg (reflectActualVariableWord d) (actualVariableSignedWord_swap d p r)
    unfold actualVariableSignedWord at h
    rw [reflectActualVariableWord_join,reflectActualVariableWord_join] at h
    exact h
  change readNamedPhysicalPort id (defaultWordPort (defaultSignedEdge d)) (roster false d u,j) =
    readNamedPhysicalPort id (defaultWordPort (defaultSignedEdge d)) (actualVariableSignedWord d v,j)
  rw [e]

#print axioms streamR_m
#print axioms namedR_swap
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
