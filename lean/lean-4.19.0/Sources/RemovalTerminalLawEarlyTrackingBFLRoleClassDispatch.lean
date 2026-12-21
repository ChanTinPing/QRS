module

public import RemovalTerminalLawEarlyTrackingBFLRoleTerminalRouting
public import RemovalTerminalLawEarlyTrackingBFLRoleFirstRootBudget
public import RemovalTerminalLawEarlyTrackingBFLRoleOrdinaryTerminalBudget
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookJointSurvival

set_option maxHeartbeats 3500000 in
theorem bflRole_terminal_before_exit_dispatch
    {N M : ℕ} (hM : 3≤M) (p ζ : ℕ→ℝ) (z : TrackingState)
    (a b : Fin N) (hab : a≠b) (T : Finset Offer)
    (hT : ∀ u,u∈T ↔ faceVerts u⊆Finset.range N) (hg : ∀ e∈z.graph,e.1<e.2)
    (w : List LadderLetter) (t : LadderState) (ht : LadderGood t)
    (hW : BFLBoundedWord M w) (hwr : ladderRun emptyLadder w=some t)
    (κ sign R : ℝ) (hsign : |sign|=1) (hp : 0<p z.index) (hζ : 0<ζ z.index)
    (hκ : (N:ℝ)*(p z.index)^2≤(1+(1/64:ℝ))*κ)
    (hGood : ∀ j∈bflStripCatalogue N M,bflPhysicalStripScore N M p ζ j z<1)
    (hResid : ((t.last+1:ℝ)+|κ-(N:ℝ)*(p z.index)^2|)*
      (bflRootedCopies t ht.1 N a b z.graph:ℝ)≤R) :
    let W := (bflRootedCopies t ht.1 N a b z.graph:ℝ)
    let B := bflSignedWeight M w.length (escapeCount w)*ζ z.index*bflTemplateScale N (p z.index) t
    let Result (y : ℕ) := ∃ F : ℝ,
      |bflRoleNumerator t ht.1 N a b T z.graph (y,t.last)-κ*W-F|≤R ∧
      -(1+(1/64:ℝ))*κ*B/3≤sign*F
    (∀ y, (y,t.last)∈t.edges → bflOuterMaximal M w → w[y-1]?≠some .escape → Result y) →
    (∀ y u, (y,t.last)∈t.edges → w=u++[.escape,.one] →
      u.length+1=y → y+2=t.last → Result y) →
    (∀ y f, (y,t.last)∈t.edges → 0<f.length → y=f.length →
      w++[.zero]=f++fanBlock f M → escapeCount w≤1 →
      ¬bflOuterMaximal M w → w[y-1]?≠some .escape → Result y) →
    ∀ y, (y,t.last)∈t.edges → Result y := by
  dsimp only
  intro hOuter hFar hFan y he
  have hU := bflRole_classify_terminal M hM w t hW hwr y he
  have HOne (hStep : y+1=t.last) (hChild : BFLBoundedWord M (w++[.one])) :
      ∃ F : ℝ, |bflRoleNumerator t ht.1 N a b T z.graph (y,t.last)-
          κ*(bflRootedCopies t ht.1 N a b z.graph:ℝ)-F|≤R ∧
        -(1+(1/64:ℝ))*κ*
          (bflSignedWeight M w.length (escapeCount w)*ζ z.index*bflTemplateScale N (p z.index) t)/3
          ≤ sign*F := by
    have h := bflRole_actual_one_face_step t y hStep
    have ht' := (ladderStep_good_count _ _ _ ht h).1
    obtain ⟨F,ha,hb⟩ := bflRole_ordinary_terminal_before_exit hM p ζ z a b hab T hT hg
      w .one rfl hChild (by decide) t _ ht ht' hwr h y he rfl κ sign hsign hp hζ hκ hGood
    exact ⟨F,ha.trans hResid,hb⟩
  cases hU with
  | firstRoot hy hl hLen =>
    subst y
    obtain ⟨hw0,ht0⟩ := bflRole_first_root_word_geometry w t hW.1 hwr hLen (by simpa [hl] using he)
    subst w
    subst t
    obtain ⟨F,ha,hb⟩ := bflRole_first_root_terminal_before_exit hM p ζ z a b hab T hT hg
      κ sign hsign hp hζ hκ hGood
    have hR : (3+|κ-(N:ℝ)*(p z.index)^2|)*(bflRootedCopies bflPairLadder (by decide) N a b z.graph:ℝ)≤R := by
      norm_num [show bflPairLadder.last=2 by rfl] at hResid
      simpa only [show (3:ℝ)=2+1 by norm_num] using hResid
    exact ⟨F,ha.trans hR,hb⟩
  | initialNear _ hStep _ hChild => exact HOne hStep hChild
  | initialFar u hm hy hz => exact hFar y u he hm hy hz
  | outer _ hmark hm => exact hOuter y he hm hmark
  | ordinaryOne hStep hChild => exact HOne hStep hChild
  | ordinaryZero hy hChild =>
    have hy' : 0<y := by
      by_cases hy0 : y=0
      · exfalso
        have ht2 := bflRole_firstRoot_support w t hW.1 hwr t.last (hy0 ▸ he)
        obtain ⟨u,hu⟩ := ladderWordAllowed_constructor (w++[.zero]) hChild.1
        rw [ladderRun_append,hwr] at hu
        simp [ladderRun,ladderStep,ht2] at hu
      · exact Nat.pos_of_ne_zero hy0
    have h := bflRole_actual_zero_face_step M hM w t y hW hwr he hy hy'
    have ht' := (ladderStep_good_count _ _ _ ht h).1
    obtain ⟨F,ha,hb⟩ := bflRole_ordinary_terminal_before_exit hM p ζ z a b hab T hT hg
      w .zero rfl hChild (by decide) t _ ht ht' hwr h y he rfl κ sign hsign hp hζ hκ hGood
    exact ⟨F,ha.trans hResid,hb⟩
  | fan f hflen hyl hfw hec hlast =>
    by_cases hmax : bflOuterMaximal M w
    · by_cases hmark : w[y-1]?=some .escape
      · have hLen := (ladder_count_exponents t w hwr).1
        have hgap : y+2≤t.last := by
          split at hlast <;> omega
        have hi := bfl_marked_incoming M hM w t hwr hW t.last (by omega) le_rfl
        have hAlt := (hi.1 y).mp he
        have hOld : olderLadderPred? w t.last=t.other := by
          unfold olderLadderPred?
          rw [show t.last-1=w.length by omega,List.take_length,hwr]
          rfl
        rcases hAlt with hnear|hfar
        · omega
        · rw [hOld] at hfar
          obtain ⟨u,hu,hY,hS⟩ := bflRole_initial_nonadjacent_class w t y hW.1 hwr
            (by omega) hfar hmark
          exact hFar y u he hu hY hS.symm
      · exact hOuter y he hmax hmark
    · by_cases hmark : w[y-1]?=some .escape
      · have hLen := (ladder_count_exponents t w hwr).1
        have hgap : y+2≤t.last := by
          split at hlast <;> omega
        have hi := bfl_marked_incoming M hM w t hwr hW t.last (by omega) le_rfl
        have hAlt := (hi.1 y).mp he
        have hOld : olderLadderPred? w t.last=t.other := by
          unfold olderLadderPred?
          rw [show t.last-1=w.length by omega,List.take_length,hwr]
          rfl
        rcases hAlt with hnear|hfar
        · omega
        · rw [hOld] at hfar
          obtain ⟨u,hu,hY,hS⟩ := bflRole_initial_nonadjacent_class w t y hW.1 hwr
            (by omega) hfar hmark
          exact hFar y u he hu hY hS.symm
      · exact hFan y f he hflen hyl hfw hec hmax hmark

end JSP960.RemovalTerminalLaw
