module

public import CriticalQueryActualLateFiniteOrdinalEdges
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem getD_fin_mem_toFinset (L : List V) (d : V) (i : Fin L.length) :
    L.getD i.val d∈L.toFinset := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt,Option.getD_some,List.mem_toFinset]
  exact List.getElem_mem i.isLt

omit [Fintype V] in
theorem enumerate_internal_pairs_of_subset {I : Type*} [Fintype I] [DecidableEq I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : I→V) (A B : Finset V)
    (hA : ∀ i,f i∈A) (hB : ∀ i,f i∈B) :
    readEnumerationPairs f (literalInducedPairs G A)=readEnumerationPairs f (literalInducedPairs G B) := by
  ext ab
  simp only [readEnumerationPairs,literalInducedPairs,mem_filter,mem_univ,true_and,
    Finset.mem_product,Prod.fst,Prod.snd,hA,hB]

omit [Fintype V] in
theorem read_spliced_ordinal_parts (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (L R : List V) (d : V) (hN : L.Nodup)
    (hS : L.toFinset∪R.toFinset=S)
    (U : Finset (ℕ×ℕ)) (hU : ∀ e∈U,e.1<L.length ∧ e.2<L.length)
    (hPrefix : literalInducedPairs G L.toFinset=
      U.image (Prod.map (fun j=>L.getD j d) (fun j=>L.getD j d)))
    (hCross : ∀ a∈L.toFinset,∀ b∈R.toFinset,¬G.Adj a b) :
    let f := fun i : Fin L.length=>L.getD i.val d
    let g := fun i : Fin R.length=>R.getD i.val d
    readEnumerationPairs (Sum.elim f g) (literalInducedPairs G S)=concatenateDisjointPairs
      (finiteOrdinalPairs L.length U) (readEnumerationPairs g (literalInducedPairs G R.toFinset)) := by
  let f := fun i : Fin L.length=>L.getD i.val d
  let g := fun i : Fin R.length=>R.getD i.val d
  have hf (i : Fin L.length) : f i∈L.toFinset := getD_fin_mem_toFinset L d i
  have hg (i : Fin R.length) : g i∈R.toFinset := getD_fin_mem_toFinset R d i
  have hX (i : Fin L.length) (j : Fin R.length) : (f i,g j)∉literalInducedPairs G S := by
    intro h
    exact hCross _ (hf i) _ (hg j) (mem_filter.mp h).2
  have hY (i : Fin L.length) (j : Fin R.length) : (g j,f i)∉literalInducedPairs G S := by
    intro h
    exact hCross _ (hf i) _ (hg j) (G.symm (mem_filter.mp h).2)
  change readEnumerationPairs (Sum.elim f g) (literalInducedPairs G S)=_
  rw [read_separate_enumerations_assemble f g _ hX hY]
  rw [enumerate_internal_pairs_of_subset G f S L.toFinset
      (fun j=>hS ▸ mem_union_left _ (hf j)) hf,
    enumerate_internal_pairs_of_subset G g S R.toFinset
      (fun j=>hS ▸ mem_union_right _ (hg j)) hg,hPrefix]
  congr 1
  exact bounded_ordinal_edge_pullback L d hN U hU

omit [Fintype V] in
theorem enumerated_list_equiv_of_nodup (L : List V) (d : V) (hL : L.Nodup) :
    ∃ e : Fin L.length≃↥L.toFinset,∀ i,(e i).val=L.getD i.val d := by
  let e : {x : V // x∈L}≃↥L.toFinset :=
    Equiv.subtypeEquivRight (fun _=>List.mem_toFinset.symm)
  refine ⟨(hL.getEquiv L).trans e,?_⟩
  intro i
  change L.get i=L.getD i.val d
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt,Option.getD_some]
  rfl

omit [Fintype V] in
/-- In the graph split, BFS names can be used as a deterministic
temporary coordinate system before an independent uniform labelling. -/
theorem uniform_after_spliced_roster_labels
    (S : Finset V) (L R : List V) (d : V)
    (hN : (L++R).Nodup) (hS : (L++R).toFinset=S)
    (E : Finset (V×V)) (e : (Fin L.length⊕Fin R.length)≃↥S) :
    uniformlyRelabelPairs (readEnumerationPairs
      (Sum.elim (fun i : Fin L.length=>L.getD i.val d) (fun i : Fin R.length=>R.getD i.val d)) E)=
      uniformlyRelabelPairs (readEnumerationPairs (Subtype.val ∘ e) E) := by
  obtain ⟨a,ha⟩:=enumerated_list_equiv_of_nodup (L++R) d hN
  let B := Equiv.subtypeEquivRight (fun x : V=>show x∈(L++R).toFinset ↔ x∈S from hS ▸ Iff.rfl)
  let castL : Fin (L.length+R.length)≃Fin (L++R).length := Fin.castOrderIso (List.length_append.symm) |>.toEquiv
  let e0 := (finSumFinEquiv.trans castL).trans (a.trans B)
  have hE : (Subtype.val ∘ e0)=Sum.elim
      (fun i : Fin L.length=>L.getD i.val d) (fun i : Fin R.length=>R.getD i.val d) := by
    funext i
    cases i with
    | inl j =>
      change (a (castL (Fin.castAdd R.length j))).val=L.getD j.val d
      rw [ha]
      exact ordinal_preappend_getD L R d j.val j.isLt
    | inr j =>
      change (a (castL (Fin.natAdd L.length j))).val=R.getD j.val d
      rw [ha]
      exact ordinal_append_getD L R d j.val
  rw [←hE]
  exact uniform_read_enumeration_independent S E e0 e

#print axioms read_spliced_ordinal_parts
#print axioms uniform_after_spliced_roster_labels
end
end JSP960.CriticalQuery.FixedSample
