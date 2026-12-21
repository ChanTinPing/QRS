module

public import TrueFourCycleIndependentOffNativeMultipleRepeatPaidPaint
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_native_chart_fork_support_card
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C) (hUnique : degreeGateUniqueBirthTop C)
    (T : Finset Offer) (hT : degreeGateTyped C T) (e f : Edge) (he : e∈C.graph) (hf : f∈C.graph)
    (k : ℕ) (hCut : ∀ i,DegreeGateSharedIndex (degreeGateResourceAddress C hs e he)
      (degreeGateResourceAddress C hs f hf) i ↔ i<k) :
    let X := degreeGateAncestralBirths C hs e he
    let Y := degreeGateAncestralBirths C hs f hf
    let V := degreeGateResourceAddress C hs e he
    let W := degreeGateResourceAddress C hs f hf
    let U := degreeGateEdgeVertices (degreeGatePositiveSupport (X.toFinset∪Y.toFinset))
    U.card=V.length+(W.length-k)+2 := by
  classical
  intro X Y V W U
  let L := X++Y.drop k
  have hLenV : V.length=X.length := degree_gate_chart_word_length C hs T hT e he
  have hLenW : W.length=Y.length := degree_gate_chart_word_length C hs T hT f hf
  have hL : L.toFinset=X.toFinset∪Y.toFinset :=
    degree_gate_chart_merged_toFinset C hs e f he hf k (fun i hi=>(hCut i).mpr hi)
  have hR : L.toFinset⊆C.roster := hL.symm ▸ union_subset
    (degree_gate_ancestral_births_geom C hs e he).1
    (degree_gate_ancestral_births_geom C hs f hf).1
  have hAnc : DegreeGateAncestral L.toFinset := by
    rw [hL]
    intro t ht
    rw [degree_gate_union_positive_support]
    exact (mem_union.mp ht).elim
      (fun h=>mem_union_left _ ((degree_gate_ancestral_births_geom C hs e he).2.1 _ h))
      (fun h=>mem_union_right _ ((degree_gate_ancestral_births_geom C hs f hf).2.1 _ h))
  have hNodup : L.Nodup := degree_gate_chart_merged_ancestry_nodup C hs e f he hf k (fun i hi=>(hCut i).mp hi)
  have hTop : Set.InjOn Offer.c ↑L.toFinset :=
    fun q hq t ht h => hUnique q (hR hq) t (hR ht) h
  have hTops : (L.toFinset.image Offer.c).card=L.length :=
    (Finset.card_image_of_injOn hTop).trans (List.toFinset_card_of_nodup hNodup)
  have hOut (x : ℕ) (hx : x<2) : x∉L.toFinset.image Offer.c := by
    intro h
    obtain ⟨q,_,hq⟩ := mem_image.mp h
    have ha := q.ab
    have hb := q.bc
    omega
  have h0 : 0∉insert 1 (L.toFinset.image Offer.c) := by
    simp [hOut 0 (by decide)]
  change (degreeGateEdgeVertices (degreeGatePositiveSupport (X.toFinset∪Y.toFinset))).card=_
  rw [←hL,degree_gate_ancestral_vertices_eq _ hAnc,Finset.card_insert_of_not_mem h0,
    Finset.card_insert_of_not_mem (hOut 1 (by decide)),hTops]
  simp [L,hLenV,hLenW,Nat.add_assoc]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
