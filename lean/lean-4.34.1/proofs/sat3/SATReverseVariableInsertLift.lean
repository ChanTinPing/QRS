module

public import SATReversePanelLift
@[expose] public section

noncomputable section
open scoped Classical
open MeasureTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {v : List RouteDigit}

def insertArray (x : Fin m → ClausePanel d) (i : Fin (m+1)) (c : ClausePanel d) :
    Fin (m+1) → ClausePanel d := (Fin.lastCases c x) ∘ (moveLastIndex i).symm

theorem insertArray_self (x : Fin m → ClausePanel d) (i : Fin (m+1)) (c : ClausePanel d) :
    insertArray x i c i=c := by
  have h : (moveLastIndex i).symm i=Fin.last m :=
    (moveLastIndex i).symm_apply_eq.mpr (moveLastFun_at_last i).symm
  rw [insertArray,Function.comp_apply,h,Fin.lastCases_last]

theorem insertArray_other (x : Fin m → ClausePanel d) (i : Fin (m+1)) (c c' : ClausePanel d)
    (j : Fin (m+1)) (h : j≠i) : insertArray x i c j=insertArray x i c' j := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
  have h : (moveLastIndex i).symm (i.succAbove k)=k.castSucc :=
    (moveLastIndex i).symm_apply_eq.mpr (moveLastFun_at_kept i k).symm
  simp only [insertArray,Function.comp_apply,h,Fin.lastCases_castSucc]

theorem insertArray_shift {a b : SignedLiteralEdgeReport d} (h : Agrees d false v a b)
    (x : Fin m → ClausePanel d) (i : Fin (m+1)) :
    ArmShift (insertArray x i (panelOfEdge d a.2)) (insertArray x i (panelOfEdge d b.2)) i v := by
  refine ⟨?_,?_,insertArray_other x i _ _⟩
  · intro j
    by_cases hj : j=i
    · subst j
      rw [insertArray_self,insertArray_self]
      change a.2.2.2=b.2.2.2
      exact congrArg Prod.snd h.2.1
    · rw [insertArray_other x i _ (panelOfEdge d b.2) j hj]
  · intro k
    rw [insertArray_self,insertArray_self]
    have hk := h.2.2 k
    rw [ite_eq_right (by decide)] at hk
    exact hk.2

def joinedPanel (s : Bool) (i : Fin (m+1)) (x : Fin (m+1) → ClausePanel d)
    (y : Fin n → ClausePanel d) : AtWordPort (SignedLiteralEdgeReport d) :=
  let l : CountedReport (LiteralEdgeReport d) := ⟨n,fun j=>armResult false x y j.val⟩
  let r : CountedReport (LiteralEdgeReport d) := ⟨m+1,fun j=>armResult true x y j.val⟩
  if s then ⟨joinSignedWords l r,Fin.natAdd n i⟩ else ⟨joinSignedWords r l,Fin.castAdd n i⟩

theorem readPanelAt_eq (s : Bool) (x : Fin m → ClausePanel d) (y : Fin n → ClausePanel d)
    (i : Fin (m+1)) (c : ClausePanel d) :
    readPanelAt d s c (flatPanel x y) i.val = joinedPanel s i (insertArray x i c) y := by
  have hp : restorePanel i.val (addPanel (flatPanel x y) c) =
      flatPanel (insertArray x i c) y := by
    simp only [restorePanel,addPanel,flatPanel,dite_eq_left i.isLt,insertArray]
  let P := flatPanel (insertArray x i c) y
  let l := actualVariableArmWord d false (fakeWorld P)
  let r := actualVariableArmWord d true (fakeWorld P)
  have hj : n+i.val<(actualVariableSignedWord d (fakeWorld P)).1 :=
    Nat.add_lt_add_left i.isLt n
  have he : readNamedPhysicalPort (panelWord d) (defaultWordPort (defaultSignedEdge d))
      (restorePanel i.val (addPanel (flatPanel x y) c),n+i.val) =
      ⟨joinSignedWords l r, Fin.natAdd n i⟩ := by
    rw [hp,readNamedPhysicalPort]
    dsimp only
    rw [panelWord_total P,dite_eq_left hj]
    rfl
  unfold readPanelAt
  dsimp only
  erw [he]
  cases s
  · exact negativeFromPositiveNamedWord_join d l r i
  · rfl

theorem variable_lift {a b : SignedLiteralEdgeReport d} (h : Agrees d false v a b)
    (P : StarPanel d) (i : Fin (P.1.1+1)) :
    WordAgrees d false v (readPanelAt d a.1 (panelOfEdge d a.2) P i.val)
      (readPanelAt d b.1 (panelOfEdge d b.2) P i.val) := by
  obtain ⟨⟨m,x⟩,⟨n,y⟩⟩ := P
  have H := insertArray_shift h x i
  erw [readPanelAt_eq a.1 x y i,readPanelAt_eq b.1 x y i,h.1]
  exact variable_join_lift b.1 i (fun j=>armResult false _ y j.val)
    (fun j=>armResult false _ y j.val) (fun j=>armResult true _ y j.val)
    (fun j=>armResult true _ y j.val) (H.other y) (H.own y)

#print axioms variable_lift
end Response.SATModel.ReverseReport
