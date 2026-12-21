module

public import SATEnergyActualNegativeWordPalm
public import SATEnergyNestedActualWordReads
@[expose] public section

/-! Reflect the complete native word, not just its selected edge label.
The old positive arm becomes the new negative arm and vice versa; each
ordered intra-arm address is preserved. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Filter Response.SATModel.CensusReturn
namespace Response.SATModel.EnergyBridge

def reflectActualVariableWord (d : ℕ) (w : CountedReport (SignedLiteralEdgeReport d)) :
    CountedReport (SignedLiteralEdgeReport d) :=
  let l := signedProfile Prod.fst w false
  let r := signedProfile Prod.fst w true
  let hn : l+r=w.1 := signedProfile_total Prod.fst w
  joinSignedWords
    ⟨r,fun j => (w.2 (Fin.cast hn (Fin.natAdd l j))).2⟩
    ⟨l,fun j => (w.2 (Fin.cast hn (Fin.castAdd r j))).2⟩

theorem reflectActualVariableWord_join (d : ℕ) (l r : CountedReport (LiteralEdgeReport d)) :
    reflectActualVariableWord d (joinSignedWords l r)=joinSignedWords r l := by
  let w := joinSignedWords l r
  have aux (m n : ℕ) (hm : m=l.1) (hn : n=r.1) (he : m+n=w.1) :
      joinSignedWords
        ⟨n,fun j => (w.2 (Fin.cast he (Fin.natAdd m j))).2⟩
        ⟨m,fun j => (w.2 (Fin.cast he (Fin.castAdd n j))).2⟩ =
        joinSignedWords r l := by
    subst m n
    refine congrArg₂ (joinSignedWords (Y:=LiteralEdgeReport d)) ?_ ?_
    · apply congrArg (Sigma.mk (β:=fun m=>Fin m→LiteralEdgeReport d) r.1)
      funext j
      change (Fin.addCases (motive:=fun _=>SignedLiteralEdgeReport d)
        (fun i : Fin l.1=>(false,l.2 i)) (fun j : Fin r.1=>(true,r.2 j))
        (Fin.natAdd l.1 j)).2 = _
      rw [Fin.addCases_right]
    · apply congrArg (Sigma.mk (β:=fun m=>Fin m→LiteralEdgeReport d) l.1)
      funext j
      change (Fin.addCases (motive:=fun _=>SignedLiteralEdgeReport d)
        (fun i : Fin l.1=>(false,l.2 i)) (fun j : Fin r.1=>(true,r.2 j))
        (Fin.castAdd r.1 j)).2 = _
      rw [Fin.addCases_left]
  exact aux _ _ (signedProfile_join l r false) (signedProfile_join l r true)
    (signedProfile_total Prod.fst w)

def negativeFromPositiveNamedWord (d : ℕ) (p : AtWordPort (SignedLiteralEdgeReport d)) :
    AtWordPort (SignedLiteralEdgeReport d) :=
  readNamedPhysicalPort id (defaultWordPort (defaultSignedEdge d))
    (reflectActualVariableWord d p.1,p.2.val-signedProfile Prod.fst p.1 false)

theorem negativeFromPositiveNamedWord_measurable (d : ℕ) :
    Measurable (negativeFromPositiveNamedWord d) := measurable_of_countable _

theorem negativeFromPositiveNamedWord_join (d : ℕ) (l r : CountedReport (LiteralEdgeReport d))
    (j : Fin r.1) :
    negativeFromPositiveNamedWord d ⟨joinSignedWords l r,Fin.natAdd l.1 j⟩ =
      ⟨joinSignedWords r l,Fin.castAdd l.1 j⟩ := by
  unfold negativeFromPositiveNamedWord
  rw [reflectActualVariableWord_join,signedProfile_join]
  change readNamedPhysicalPort id (defaultWordPort (defaultSignedEdge d))
    (joinSignedWords r l,l.1+j.val-l.1) = _
  rw [show l.1+j.val-l.1=j.val by omega]
  have hj : j.val < (joinSignedWords r l).1 := by change j.val<r.1+l.1; omega
  simp only [readNamedPhysicalPort,id_eq,dite_eq_left hj]
  rfl

theorem variablePortSymbol_negative_swap (d : ℕ) (p : WholeStar)
    (r : ChildHistoryFamily (gatherStar p)) (j : Fin p.1.1) :
    flipLiteralSign d (variablePortSymbol d false j.val
      (p.swap,assembledHalf _ (swapStarChildReports p r))) =
      variablePortSymbol d true j.val (p,assembledHalf _ r) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · apply Prod.ext
      · change decide (¬ previousArmSafe true none (p.swap,assembledHalf _ (swapStarChildReports p r)) ∧
          previousArmSafe false (some j.val) (p.swap,assembledHalf _ (swapStarChildReports p r))) =
          decide (¬ previousArmSafe false none (p,assembledHalf _ r) ∧
            previousArmSafe true (some j.val) (p,assembledHalf _ r))
        rw [previousArmSafe_swapSigns,previousArmSafe_swapSigns]
        rfl
      · exact namedHit_swap p r false j

theorem actualVariableSignedWord_swap (d : ℕ) (p : WholeStar)
    (r : ChildHistoryFamily (gatherStar p)) :
    actualVariableSignedWord d (p.swap,assembledHalf _ (swapStarChildReports p r)) =
      joinSignedWords (actualVariableArmWord d true (p,assembledHalf _ r))
        (actualVariableArmWord d false (p,assembledHalf _ r)) := by
  unfold actualVariableSignedWord
  congr 1
  · change (⟨p.1.1,fun j : Fin p.1.1=>(variablePortSymbol d false j.val
      (p.swap,assembledHalf _ (swapStarChildReports p r))).2⟩ : CountedReport (LiteralEdgeReport d)) =
        ⟨p.1.1,fun j=>(variablePortSymbol d true j.val (p,assembledHalf _ r)).2⟩
    congr 1
    funext j
    have h := congrArg Prod.snd (variablePortSymbol_negative_swap d p r j)
    exact h
  · change (⟨p.2.1,fun j : Fin p.2.1=>(variablePortSymbol d true j.val
      (p.swap,assembledHalf _ (swapStarChildReports p r))).2⟩ : CountedReport (LiteralEdgeReport d)) =
        ⟨p.2.1,fun j=>(variablePortSymbol d false j.val (p,assembledHalf _ r)).2⟩
    congr 1
    funext j
    have h := congrArg Prod.snd (variablePortSymbol_swapSigns d p r j)
    exact h

theorem actualVariableNamedRead_swap (d : ℕ) (p : WholeStar)
    (r : ChildHistoryFamily (gatherStar p)) (j : Fin p.2.1) :
    negativeFromPositiveNamedWord d (actualVariableNamedRead d
      ((p.swap,assembledHalf _ (swapStarChildReports p r)),p.1.1+j.val)) =
      actualVariableNamedRead d ((p,assembledHalf _ r),j.val) := by
  let l := actualVariableArmWord d true (p,assembledHalf _ r)
  let s := actualVariableArmWord d false (p,assembledHalf _ r)
  have hL : j.val < (joinSignedWords s l).1 := by
    change j.val<p.2.1+p.1.1
    omega
  have hR : p.1.1+j.val < (joinSignedWords l s).1 := by
    change p.1.1+j.val<p.1.1+p.2.1
    omega
  have he : actualVariableSignedWord d (p.swap,assembledHalf _ (swapStarChildReports p r))=
      joinSignedWords l s := actualVariableSignedWord_swap d p r
  unfold actualVariableNamedRead
  change negativeFromPositiveNamedWord d
    (readNamedPhysicalPort id (defaultWordPort (defaultSignedEdge d))
      (actualVariableSignedWord d (p.swap,assembledHalf _ (swapStarChildReports p r)),p.1.1+j.val)) =
    readNamedPhysicalPort id (defaultWordPort (defaultSignedEdge d)) (joinSignedWords s l,j.val)
  rw [he]
  simp only [readNamedPhysicalPort,id_eq,dite_eq_left hL,dite_eq_left hR]
  exact negativeFromPositiveNamedWord_join d l s j

#print axioms negativeFromPositiveNamedWord_join
#print axioms actualVariableNamedRead_swap
end Response.SATModel.EnergyBridge
