module

public import RemovalTerminalLawEarlyTrackingBFLRoleStateChildren
public import RemovalTerminalLawEarlyTrackingBFLRoleRootSwap
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookJointSurvival

theorem bflRole_ones_bounded (M n : ℕ) (hM : 3≤M) (hN : n≤3*M-1) :
    BFLBoundedWord M (List.replicate n .one) := by
  have hEsc : escapeCount (List.replicate n .one)=0 := by simp [escapeCount]
  have hZero (w : List LadderLetter) (h : LadderLetter.zero∈w)
      (p q : List LadderLetter) : List.replicate n .one ≠ p++w++q := by
    intro hW
    have H : LadderLetter.zero∈List.replicate n .one := by rw [hW]; simp [h]
    simp at H
  have hE (w : List LadderLetter) (h : LadderLetter.escape∈w) :
      ¬wordContains (List.replicate n .one) w := by
    rintro ⟨p,q,hW⟩
    have H : LadderLetter.escape∈List.replicate n .one := by rw [hW]; simp [h]
    simp at H
  refine ⟨⟨?_,by simp [hEsc],hE _ (by simp),hE _ (by simp),hE _ (by simp)⟩,
    ?_,Or.inl ⟨hEsc,by simpa using hN⟩⟩
  · rintro ⟨p,t,_,hW⟩
    exact hZero [.zero] (by simp) p t hW
  · rintro ⟨p,t,_,hW⟩
    have hz : LadderLetter.zero∈fanBlock p M := by
      unfold fanBlock
      simp only [List.mem_cons,reduceCtorEq,false_or,List.mem_replicate,and_true]
      split <;> omega
    exact hZero _ hz p t hW

set_option maxHeartbeats 1700000 in
theorem bflRole_actual_pairs_before_exit
    {N M : ℕ} (hM : 3≤M) (p ζ : ℕ→ℝ) (z : TrackingState)
    (a b : Fin N) (hab : a≠b) (T : Finset Offer)
    (hT : ∀ t,t∈T ↔ faceVerts t⊆Finset.range N) (hg : ∀ e∈z.graph,e.1<e.2)
    (hp : 0<p z.index) (hζ : 0<ζ z.index)
    (hGood : ∀ j∈bflStripCatalogue N M,bflPhysicalStripScore N M p ζ j z<1) :
    |((allPairWedges T z.graph (canonicalEdge a.val b.val)).card:ℝ)-(N:ℝ)*(p z.index)^2|≤
      bflSignedWeight M 1 0*ζ z.index*((N:ℝ)*(p z.index)^2) := by
  have hs : LadderGood emptyLadder := by simp [LadderGood,emptyLadder]
  have ht : LadderGood bflPairLadder := (ladderStep_good_count _ _ _ hs (by rfl :
    ladderStep emptyLadder .one=some bflPairLadder)).1
  have h := bflRole_actual_child_under_strips hM p ζ z a b hab [] .one emptyLadder bflPairLadder hs ht
    (bflRole_ones_bounded M 1 hM (by omega)) rfl rfl hp hζ hGood
  dsimp only at h
  rw [bflRole_one_count a b hab z.graph T hT hg,bflRole_empty_count a b hab,
    bflTemplateScale_empty] at h
  norm_num [LadderLetter.edgeCount,escapeCount] at h
  exact h

theorem bflRole_actual_live_rows_before_exit
    {N M : ℕ} (hM : 3≤M) (p ζ : ℕ→ℝ) (z : TrackingState) (T : Finset Offer)
    (hT : ∀ t,t∈T ↔ faceVerts t⊆Finset.range N) (hg : ∀ e∈z.graph,e.1<e.2 ∧ e.2<N)
    (hp : 0<p z.index) (hζ : 0<ζ z.index)
    (hGood : ∀ j∈bflStripCatalogue N M,bflPhysicalStripScore N M p ζ j z<1)
    (κ : ℝ) (e : Edge) (he : e∈z.graph) :
    |((trackingWedges T z.graph e).card:ℝ)-κ|≤
      bflSignedWeight M 1 0*ζ z.index*((N:ℝ)*(p z.index)^2)+|(N:ℝ)*(p z.index)^2-κ| := by
  obtain ⟨hl,hN⟩ := hg e he
  let a : Fin N := ⟨e.1,hl.trans hN⟩
  let b : Fin N := ⟨e.2,hN⟩
  have hab : a≠b := fun h => hl.ne (congrArg Fin.val h)
  have hE : canonicalEdge a.val b.val=e := by
    change (min e.1 e.2,max e.1 e.2)=e
    rw [min_eq_left hl.le,max_eq_right hl.le]
  have h := bflRole_actual_pairs_before_exit hM p ζ z a b hab T hT
    (fun ed h => (hg ed h).1) hp hζ hGood
  rw [hE,allPairWedges_eq_live T z.graph e he] at h
  have h1 := abs_add_le (((trackingWedges T z.graph e).card:ℝ)-(N:ℝ)*(p z.index)^2)
    ((N:ℝ)*(p z.index)^2-κ)
  rw [sub_add_sub_cancel] at h1
  exact h1.trans (add_le_add_left h _)

end JSP960.RemovalTerminalLaw
