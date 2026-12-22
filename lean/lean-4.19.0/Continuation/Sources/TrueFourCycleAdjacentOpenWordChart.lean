module

-- Source-only: an actual open oriented word has exactly one label chart and no closing letter.
public import TrueFourCycleEffectiveShortOccupiedPathChart
public import TrueFourCyclePreplantedPathCore
public import TrueFourCycleNativeConeDirectedGate
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped Classical
noncomputable section

def AdjacentOpenRealLabels (g : Graph) (v L : ℕ) :=
  {xs : Fin (L+1)↪ℕ //
    (∀ i,coneSpoke v xs i∈g.toFinset) ∧ (∀ j,coneRim xs j∈g.toFinset)}

def AdjacentOpenRealWord (g : Graph) (v : GraphVertex g) (D : ℝ) (L : ℕ) :=
  {xs : Fin (L+1)↪effectivePhysicalSpoke g v //
    ∀ j : Fin L,effectivePhysicalLink g v D (xs j.castSucc) (xs j.succ)≠0}

theorem adjacent_offendpoint_of_sorted_spoke (v x : ℕ) :
    offEndpoint v (edge v x)=x := by
  rcases le_total v x with h|h
  · simp [edge_of_le h,offEndpoint]
  · rw [edge_comm,edge_of_le h]
    by_cases he : x=v <;> simp [offEndpoint,he]

def adjacentOpenLabelsEmbedding (g : Graph) (v : GraphVertex g) (L : ℕ)
    (x : AdjacentOpenRealLabels g v.val L) :
    Fin (L+1)↪effectivePhysicalSpoke g v := by
  let e (i : Fin (L+1)) : CutEdge g := ⟨coneSpoke v.val x.val i,x.property.1 i⟩
  let hEnd (i : Fin (L+1)) : endpointOf (e i).val v.val := by
    change endpointOf (edge v.val (x.val i)) v.val
    unfold endpointOf
    rcases le_total v.val (x.val i) with h|h
    · rw [edge_of_le h]
      exact Or.inl rfl
    · rw [edge_comm,edge_of_le h]
      exact Or.inr rfl
  refine ⟨fun i=>⟨e i,hEnd i⟩,?_⟩
  intro i j h
  have h' : offEndpoint v.val (edge v.val (x.val i)) =
      offEndpoint v.val (edge v.val (x.val j)) :=
    congrArg (fun u : effectivePhysicalSpoke g v=>offEndpoint v.val u.val.val) h
  simp only [adjacent_offendpoint_of_sorted_spoke] at h'
  exact x.val.injective h'

theorem adjacent_open_labels_embedding_offendpoint (g : Graph) (v : GraphVertex g) (L : ℕ)
    (x : AdjacentOpenRealLabels g v.val L)
    (j : Fin (L+1)) :
    offEndpoint v.val ((adjacentOpenLabelsEmbedding g v L x j).val.val)=x.val j :=
  adjacent_offendpoint_of_sorted_spoke _ _

def adjacentOpenLabelsToWord (g : Graph) (v : GraphVertex g) (L : ℕ) {D : ℝ}
    (hD : D≠0)
    (x : AdjacentOpenRealLabels g v.val L) : AdjacentOpenRealWord g v D L := by
  refine ⟨adjacentOpenLabelsEmbedding g v L x,?_⟩
  intro j
  have hNe : x.val j.castSucc≠x.val j.succ := by
    intro h
    have H := congrArg Fin.val (x.val.injective h)
    change j.val=j.val+1 at H
    omega
  have hR := x.property.2 j
  unfold effectivePhysicalLink
  rw [adjacent_open_labels_embedding_offendpoint,adjacent_open_labels_embedding_offendpoint,ite_eq_left ⟨hNe,hR⟩]
  exact inv_ne_zero hD

def adjacentOpenWordToLabels (g : Graph) (v : GraphVertex g) (L : ℕ) (D : ℝ)
    (hs : ∀ e∈g.toFinset,e.1<e.2)
    (x : AdjacentOpenRealWord g v D L) : AdjacentOpenRealLabels g v.val L := by
  let l : effectivePhysicalSpoke g v↪ℕ :=
    ⟨fun u=>offEndpoint v.val u.val.val,effective_physical_offendpoint_injective g v hs⟩
  refine ⟨x.val.trans l,⟨?_,?_⟩⟩
  · intro j
    change edge v.val (offEndpoint v.val (x.val j).val.val)∈g.toFinset
    rw [(star_edge_offEndpoint v.val _ (hs _ (x.val j).val.property) (x.val j).property).1]
    exact (x.val j).val.property
  · intro j
    have h := x.property j
    unfold effectivePhysicalLink at h
    split at h
    · rename_i hR
      exact hR.2
    · exact (h rfl).elim

def adjacentOpenNamedWordEquiv (g : Graph) (v : GraphVertex g) (L : ℕ) {D : ℝ}
    (hD : D≠0) (hs : ∀ e∈g.toFinset,e.1<e.2) :
    AdjacentOpenRealLabels g v.val L ≃ AdjacentOpenRealWord g v D L where
  toFun := adjacentOpenLabelsToWord g v L hD
  invFun := adjacentOpenWordToLabels g v L D hs
  left_inv x := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    exact adjacent_open_labels_embedding_offendpoint g v L x i
  right_inv x := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    apply effective_physical_offendpoint_injective g v hs
    exact adjacent_open_labels_embedding_offendpoint g v L
      (adjacentOpenWordToLabels g v L D hs x) i

theorem adjacent_open_labels_no_short_endpoint_charge
    (g : Graph) (v a c L : ℕ) (x : AdjacentOpenRealLabels g v L)
    (h₀ : x.val 0=a) (hL : x.val (Fin.last L)=c)
    (hDistinct : a≠c) (hAbsent : edge a c∉g.toFinset) : 2≤L := by
  by_contra hm
  have h : L=0 ∨ L=1 := by omega
  rcases h with h|h <;> subst L
  · have hEnd : (0:Fin (0+1))=Fin.last 0 := rfl
    rw [hEnd] at h₀
    exact hDistinct (h₀.symm.trans hL)
  · have h := x.property.2 (0:Fin 1)
    change edge (x.val 0) (x.val (Fin.last 1))∈g.toFinset at h
    rw [h₀,hL] at h
    exact hAbsent h

#print axioms adjacentOpenNamedWordEquiv
#print axioms adjacent_open_labels_no_short_endpoint_charge
end
end JSP960.TrueFourCycle
