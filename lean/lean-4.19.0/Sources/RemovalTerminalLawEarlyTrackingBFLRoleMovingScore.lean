module

public import RemovalTerminalLawEarlyTrackingBFLRoleCatalogue
public import RemovalTerminalLawEarlyTrackingBFLRoleLadderScale
public import RemovalTerminalLawEarlyTrackingBFLRoleBase
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess

def bflWordState (w : List LadderLetter) : LadderState :=
  (ladderRun emptyLadder w).getD emptyLadder

theorem bflWordState_good (w : List LadderLetter) : LadderGood (bflWordState w) := by
  have he : LadderGood emptyLadder := by simp [LadderGood,emptyLadder]
  unfold bflWordState
  cases h : ladderRun emptyLadder w with
  | none => exact he
  | some u => exact (ladderRun_good_count _ _ _ he h).1

theorem bflWordState_of_actual (w : List LadderLetter) (s : LadderState)
    (h : ladderRun emptyLadder w=some s) : bflWordState w=s := by simp [bflWordState,h]

noncomputable def bflPhysicalWordCount {N : ℕ} (w : List LadderLetter) (a b : Fin N)
    (g : Graph) : ℝ :=
  bflRootedCopies (bflWordState w) (bflWordState_good w).1 N a b g

noncomputable def bflPhysicalWordScale (N : ℕ) (p : ℝ) (w : List LadderLetter) : ℝ :=
  bflTemplateScale N p (bflWordState w)

noncomputable def bflStripSign : Bool→ℝ
  | false => -1
  | true => 1

theorem abs_bflStripSign (σ : Bool) : |bflStripSign σ|=1 := by cases σ <;> norm_num [bflStripSign]

noncomputable def bflPhysicalStripScore (N M : ℕ)
    (p ζ : ℕ→ℝ) (j : List LadderLetter×(Fin N×Fin N)×Bool) (z : TrackingState) : ℝ :=
  let w := j.1
  let W := bflPhysicalWordCount w j.2.1.1 j.2.1.2 z.graph
  let V := bflPhysicalWordCount w.dropLast j.2.1.1 j.2.1.2 z.graph
  let S := bflPhysicalWordScale N (p z.index) w
  let S₀ := bflPhysicalWordScale N (p z.index) w.dropLast
  bflStripSign j.2.2*(W-S/S₀*V)/(bflSignedWeight M w.length (escapeCount w)*ζ z.index*S)

theorem bflPhysical_pair_strip_score (N M : ℕ) (p ζ : ℕ→ℝ)
    (a b : Fin N) (hab : a≠b) (T : Finset Offer) (z : TrackingState)
    (hT : ∀ t,t∈T ↔ BookJointSurvival.faceVerts t⊆Finset.range N)
    (hg : ∀ e∈z.graph,e.1<e.2) (σ : Bool) :
    bflPhysicalStripScore N M p ζ ([.one],(a,b),σ) z =
      bflStripSign σ*(((allPairWedges T z.graph (canonicalEdge a.val b.val)).card:ℝ)
        -(N:ℝ)*(p z.index)^2)/
        (bflSignedWeight M 1 0*ζ z.index*((N:ℝ)*(p z.index)^2)) := by
  have hRun : ladderRun emptyLadder [.one]=some (ladderAppend emptyLadder (some 0)) := rfl
  have hE : bflWordState []=emptyLadder := rfl
  have hS : bflWordState [.one]=ladderAppend emptyLadder (some 0) := bflWordState_of_actual _ _ hRun
  have hr : ([LadderLetter.one]).dropLast=[] := rfl
  have hP : bflPhysicalWordCount [.one] a b z.graph =
      ((allPairWedges T z.graph (canonicalEdge a.val b.val)).card:ℝ) := by
    unfold bflPhysicalWordCount
    simp only [hS,bflRole_one_count a b hab z.graph T hT hg]
  have hQ : bflPhysicalWordCount [] a b z.graph=1 := by
    unfold bflPhysicalWordCount
    simp only [hE,bflRole_empty_count a b hab z.graph,Nat.cast_one]
  have h1 : bflPhysicalWordScale N (p z.index) [.one]=(N:ℝ)*(p z.index)^2 := by
    unfold bflPhysicalWordScale
    rw [hS,bflTemplateScale_step N (p z.index) emptyLadder (ladderAppend emptyLadder (some 0)) .one
      (by simp [LadderGood,emptyLadder]) rfl]
    simp [LadderLetter.edgeCount]
  have h0 : bflPhysicalWordScale N (p z.index) []=1 := by
    simp [bflPhysicalWordScale,hE]
  simp [bflPhysicalStripScore,hr,hP,hQ,h1,h0,escapeCount]

end JSP960.RemovalTerminalLaw
