module

-- Source-only: real live induced open roster reindexed exactly to direct physical words.
public import TrueFourCycleAdjacentOpenWordInduced
public import TrueFourCycleNativeInitialAcceptedPrefixAverage
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

def AdjacentAnchoredGenuinePath (n : ℕ) (g : Graph) (L v a c : ℕ) :=
  {x : ValidAnchoredInitialLink n L v a c //
    let xs := x.val.val
    (∀ i,coneSpoke v xs i∈g.toFinset) ∧ (∀ i,coneRim xs i∈g.toFinset) ∧
    within (conePathVertices v xs) ((conePathClosure xs)::g).toFinset=conePathCore v xs}

def AdjacentAnchoredPhysicalWord (g : Graph) (v : GraphVertex g) (D : ℝ) (L a c : ℕ) :=
  {x : AdjacentOpenRealWord g v D L //
    let f (i : Fin (L+1)) := offEndpoint v.val (x.val i).val.val
    f 0=a ∧ f (Fin.last L)=c ∧
    ∀ i j : Fin (L+1),i.val+1<j.val → ¬(i.val=0 ∧ j.val=L) → edge (f i) (f j)∉g.toFinset}

def adjacentAnchoredGenuineLabels {n : ℕ} {g : Graph} {L v a c : ℕ}
    (x : AdjacentAnchoredGenuinePath n g L v a c) : AdjacentOpenRealLabels g v L :=
  ⟨x.val.val.val,x.property.1,x.property.2.1⟩

def adjacentAnchoredGenuineToPhysical {n : ℕ} {g : Graph} (L : ℕ)
    (v : GraphVertex g) {a c : ℕ} {D : ℝ}
    (hD : D≠0) (hL : 2≤L) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (x : AdjacentAnchoredGenuinePath n g L v.val a c) :
    AdjacentAnchoredPhysicalWord g v D L a c := by
  let w := adjacentAnchoredGenuineLabels x
  let y := adjacentOpenLabelsToWord g v L hD w
  have hVert (i : Fin (L+1)) : offEndpoint v.val (y.val i).val.val=x.val.val.val i :=
    adjacent_open_labels_embedding_offendpoint g v L w i
  refine ⟨y,?_,?_,?_⟩
  · exact (hVert 0).trans x.val.val.property.1
  · exact (hVert (Fin.last L)).trans x.val.val.property.2.1
  · intro i j hlt hn
    have hh := (adjacent_open_real_word_induced_iff hL hCanon w).mp x.property.2.2 i j hlt hn
    change edge (offEndpoint v.val (y.val i).val.val)
      (offEndpoint v.val (y.val j).val.val)∉g.toFinset
    rw [hVert i,hVert j]
    exact hh

def adjacentAnchoredPhysicalToGenuine {n : ℕ} {g : Graph} (L : ℕ)
    (v : GraphVertex g) {a c : ℕ} {D : ℝ}
    (hL : 2≤L) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hBound : ∀ e∈g.toFinset,e.2<n) (x : AdjacentAnchoredPhysicalWord g v D L a c) :
    AdjacentAnchoredGenuinePath n g L v.val a c := by
  let w := adjacentOpenWordToLabels g v L D hCanon x.val
  have hN (i : Fin (L+1)) : w.val i<n :=
    (effectivePhysicalRimOf n g v hCanon hBound (x.val.val i)).isLt
  have hA (i : Fin (L+1)) : v.val≠w.val i :=
    ((star_edge_offEndpoint v.val _ (hCanon _ (x.val.val i).val.property)
      (x.val.val i).property).2).symm
  have hi := (adjacent_open_real_word_induced_iff hL hCanon w).mpr x.property.2.2
  exact ⟨⟨⟨w.val,x.property.1,x.property.2.1,hN⟩,hA⟩,w.property.1,w.property.2,hi⟩

/-- Start and end labels are fixed and orientation is retained. In particular
no quotient by reversal or additional factor of two enters the open sum. -/
def adjacentAnchoredGenuinePhysicalEquiv {n : ℕ} {g : Graph} (L : ℕ)
    (v : GraphVertex g) {a c : ℕ} {D : ℝ}
    (hD : D≠0) (hL : 2≤L) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hBound : ∀ e∈g.toFinset,e.2<n) :
    AdjacentAnchoredGenuinePath n g L v.val a c ≃ AdjacentAnchoredPhysicalWord g v D L a c where
  toFun := adjacentAnchoredGenuineToPhysical L v hD hL hCanon
  invFun := adjacentAnchoredPhysicalToGenuine L v hL hCanon hBound
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : AdjacentOpenRealLabels g v.val L=>z.val)
      ((adjacentOpenNamedWordEquiv g v L hD hCanon).left_inv (adjacentAnchoredGenuineLabels w))
  right_inv w := by
    apply Subtype.ext
    exact (adjacentOpenNamedWordEquiv g v L hD hCanon).right_inv w.val

#print axioms adjacentAnchoredGenuinePhysicalEquiv
end
end JSP960.TrueFourCycle
