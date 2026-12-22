module

public import TrueFourCycleMarkedPathEnrolled
public import TrueFourCycleMixedBirthJobIndex
public import BookJointSurvivalParameterizedShape
public import BookJointSurvivalPairedCut
@[expose] public section

/-! A genuine signed pivot is recorded in a fixed-size shape extension,
not by a separate sum over all cubic many possible physical types.
Adding its ordinary face edges (at most three) ensures that the
labelled decoded scaffold already determines it from two edge indices. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section

def pivotMarks {m : ℕ} (L : BirthLog m) (offers : Finset Offer) (T : Offer) : Finset Edge :=
  L.repairMarks offers ∪ (faceEdges T ∩ L.ordinary)

theorem pivotMarks_card {m : ℕ} (L : BirthLog m) (offers : Finset Offer) (T : Offer)
    (a : ℕ) (hSparse : ∀ U, (within U L.seed).card ≤ a*U.card) :
    (pivotMarks L offers T).card ≤ (2*a+12)*L.extra.card+3 := by
  exact (Finset.card_union_le ..).trans
    (Nat.add_le_add (L.repairMarks_card offers a hSparse) (by
      simpa only [faceEdges_card] using Finset.card_le_card (Finset.inter_subset_left :
        faceEdges T ∩ L.ordinary ⊆ faceEdges T)))

theorem pivot_in_selected_scaffold {m : ℕ} (L : BirthLog m) (offers : Finset Offer) (T : Offer)
    (hT : faceEdges T ⊆ L.ordinary ∪ L.extra) :
    faceEdges T ⊆ L.scaffold (L.retainedBirths (pivotMarks L offers T)) L.extra := by
  intro e he
  rcases Finset.mem_union.mp (hT he) with ho | hx
  · exact L.ordinary_marks_on_scaffold _ (Finset.union_subset (L.repairMarks_ordinary offers)
      Finset.inter_subset_right) (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨he,ho⟩))
  · exact Finset.mem_union_right _ hx

def decodePivotInScaffold (C : Finset Edge) {cap : ℕ} (x y : Fin cap) : Option Offer := by
  classical
  let a := dictionaryRead C (0,0) x
  let b := dictionaryRead C (0,0) y
  exact if h : ∃ T, a ≠ b ∧ a ∈ faceEdges T ∧ b ∈ faceEdges T then
    some (Classical.choose h)
  else none

theorem two_edge_pivot_code (C : Finset Edge) {cap : ℕ}
    (hC : C.card ≤ cap) (hPos : 0 < cap) (T : Offer)
    (hT : faceEdges T ⊆ C) :
    ∃ x y : Fin cap, decodePivotInScaffold C x y = some T := by
  classical
  have hTwo : 1 < (faceEdges T).card := by rw [faceEdges_card]; decide
  obtain ⟨u,hu,v,hv,hne⟩ := Finset.one_lt_card.mp hTwo
  let x := dictionaryTotalRef C hC hPos u
  let y := dictionaryTotalRef C hC hPos v
  refine ⟨x,y,?_⟩
  unfold decodePivotInScaffold
  dsimp only [x,y]
  rw [dictionary_total_roundtrip C hC hPos (0,0) u (hT hu),
    dictionary_total_roundtrip C hC hPos (0,0) v (hT hv)]
  have he : ∃ U, u ≠ v ∧ u ∈ faceEdges U ∧ v ∈ faceEdges U := ⟨T,hne,hu,hv⟩
  rw [dite_eq_left he]
  congr 1
  exact offer_eq_of_two_edges hne (Classical.choose_spec he).2.1
    (Classical.choose_spec he).2.2 hu hv

theorem pairedPivotPath_contains_pivot {O T V : Type*} [LinearOrder V]
    (children : O → List O) (kind : O → T) (target : T)
    (k : ℕ) {left right : O → V} {t : V} {rs path : List O}
    (h : PairedPivotPath children kind target k left right t rs path) :
    ∃ o ∈ path, kind o = target := by
  induction k generalizing left right t rs path with
  | zero => cases h
  | succ k ih =>
    cases path with
    | nil => cases h
    | cons o os =>
      obtain ⟨_,_,_,_,_,_,hB⟩ := h
      rcases hB with ⟨he,_⟩ | ⟨_,_,_,hB⟩
      · exact ⟨o,List.mem_cons_self,he⟩
      · obtain ⟨u,hu,he⟩ := ih hB
        exact ⟨u,List.mem_cons_of_mem _ hu,he⟩

set_option maxHeartbeats 1400000 in
theorem actual_mixed_pivotal_scaffold_code
    {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}
    (P : Presentation O C g os) (k : ℕ) (Js : List (MixedJob O C V))
    (left right : O → V) (root : C) (t : V)
    (hLeft : MixedJob.mk left root t ∈ Js) (hRight : MixedJob.mk right root t ∈ Js)
    (target : Offer) (path : List O)
    (hPath : PairedPivotPath (P.catalog ∘ P.next) P.kind target k left right t (P.catalog root) path)
    (seen : Finset ℕ) (hSeen : ∀ J ∈ Js, coversFocus seen (P.data J.root).focus)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (seed : Finset Edge)
    (hSeed : seed ⊆ within seen g.toFinset) (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (offers : Finset Offer) (a n : ℕ) (hSparse : ∀ U, (within U seed).card ≤ a*U.card)
    (hInitial : seen.card ≤ 2*seed.card) :
    let L := (mixedTrace_chronology P k Js seen hSeen).birthLog P hHost hCanon hSeed
    let M := pivotMarks L offers target
    let b := (L.retainedBirths M).card
    let j := L.extra.card
    (∀ i, L.label i < n) → 0 < j →
    ∃ (F : LabelledPlane (Edge ⊕ Fin (mixedPhysicalBirths P k seen Js).length))
      (code : NumericShapeCode n seed.card b j (2*a+15)) (u v : Fin (seed.card+2*b+j)),
      (∀ x p, (x,p) ∈ F.entries none ↔
        x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p) ∧
      let G := F.mapNodes L.visibleShapeNode
      decodeNumericShape seed seen code = some (G,L.extra,M) ∧
      (G.decodedScaffold seed L.extra).card = seed.card+j+2*b ∧
      decodePivotInScaffold (G.decodedScaffold seed L.extra) u v = some target := by
  classical
  dsimp only
  let H := mixedTrace_chronology P k Js seen hSeen
  let L := H.birthLog P hHost hCanon hSeed
  let M := pivotMarks L offers target
  intro hLabels hj
  change 0 < L.extra.card at hj
  have hPos : 0 < L.seed.card+L.extra.card := by omega
  obtain ⟨w,hw,hW⟩ := pairedPivotPath_contains_pivot _ _ target k hPath
  have hKnown := pairedPivotPath_enrolled_in_mixed_trace P k Js left right root t hLeft hRight
    target path hPath seen hSeen hHost hCanon seed hSeed hEnabled w hw
  rw [hW] at hKnown
  have hT : faceEdges target ⊆ L.ordinary ∪ L.extra := hKnown.1
  have hMOrd : M ⊆ L.ordinary :=
    Finset.union_subset (L.repairMarks_ordinary offers) Finset.inter_subset_right
  have hSz : M.card ≤ (2*a+15)*L.extra.card := by
    have h0 := pivotMarks_card L offers target a hSparse
    rw [show (2*a+15)*L.extra.card = (2*a+12)*L.extra.card + 3*L.extra.card by ring]
    exact h0.trans (Nat.add_le_add_left (by omega) _)
  obtain ⟨F,code,hF,hCode⟩ := L.actual_parameterized_shape offers M _
    hMOrd hSz Finset.subset_union_left hLabels hInitial hPos
  let G := F.mapNodes L.visibleShapeNode
  have hSc : G.decodedScaffold seed L.extra = L.scaffold (L.retainedBirths M) L.extra :=
    L.decodedScaffold_eq M F L.extra hF
  have hCard : (G.decodedScaffold seed L.extra).card = seed.card+L.extra.card+2*(L.retainedBirths M).card := by
    rw [hSc,L.scaffold_exact_card _ Finset.Subset.rfl]
    rfl
  have hBound : (G.decodedScaffold seed L.extra).card ≤ seed.card+2*(L.retainedBirths M).card+L.extra.card := by omega
  have hPos' : 0 < seed.card+2*(L.retainedBirths M).card+L.extra.card := by omega
  obtain ⟨u,v,hRead⟩ := two_edge_pivot_code _ hBound hPos' target
    (hSc ▸ pivot_in_selected_scaffold L offers target hT)
  exact ⟨F,code,u,v,hF,hCode,hCard,hRead⟩

end
end JSP960.TrueFourCycle

