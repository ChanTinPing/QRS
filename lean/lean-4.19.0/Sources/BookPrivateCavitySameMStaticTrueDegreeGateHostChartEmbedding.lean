module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostChartMergedSet
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

private theorem degree_gate_list_toFinset_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : α→β) (L : List α) : (L.map F).toFinset=L.toFinset.image F := by
  ext x
  simp only [mem_image,mem_univ,true_and,List.mem_toFinset,List.mem_ofFn]
  simp
theorem degree_gate_chart_fresh_embedding (C : DegreeGateCoverChart) (hUnique : degreeGateUniqueBirthTop C)
    (L : List Offer) (hL : L.Nodup) (hR : L.toFinset⊆C.roster) (hA : DegreeGateAncestral L.toFinset)
    (N : ℕ) (hV : ∀ x∈degreeGateEdgeVertices (degreeGatePositiveSupport L.toFinset),C.φ x<N)
    (hInj : Set.InjOn C.φ ↑(degreeGateEdgeVertices (degreeGatePositiveSupport L.toFinset))) :
    let Z := 0::1::L.map Offer.c
    ∃ f : Fin (L.length+2)→Fin N,
      Function.Injective f ∧ List.ofFn (fun i=>(f i).val)=Z.map C.φ ∧
      (Finset.univ.image fun i=>(f i).val) =
        (degreeGateEdgeVertices (degreeGatePositiveSupport L.toFinset)).image C.φ := by
  intro Z
  have hZ : Z.toFinset=degreeGateEdgeVertices (degreeGatePositiveSupport L.toFinset) := by
    rw [degree_gate_ancestral_vertices_eq _ hA]
    simp [Z,degree_gate_list_toFinset_map]
  have hZlen : Z.length=L.length+2 := by simp [Z]
  have hNodup : Z.Nodup := by
    have hm : (L.map Offer.c).Nodup := hL.map_on fun q hq t ht h => hUnique q
      (hR (List.mem_toFinset.mpr hq)) t (hR (List.mem_toFinset.mpr ht)) h
    have h01 (x : ℕ) (hx : x<2) : x∉L.map Offer.c := by
      intro h
      obtain ⟨t,_,h⟩ := List.mem_map.mp h
      have ha := t.ab
      have hb := t.bc
      omega
    exact List.nodup_cons.mpr ⟨by
      simp only [List.mem_cons,not_or]
      exact ⟨by decide,h01 0 (by decide)⟩,List.nodup_cons.mpr ⟨h01 1 (by decide),hm⟩⟩
  have hi (i : Fin (L.length+2)) : i.val<Z.length := hZlen.symm ▸ i.isLt
  let f (i : Fin (L.length+2)) : Fin N :=
    ⟨C.φ (Z[i.val]'(hi i)),hV _ (hZ ▸ List.mem_toFinset.mpr (List.getElem_mem (hi i)))⟩
  have hF : Function.Injective f := by
    intro i j h
    have he : C.φ (Z[i.val]'(hi i))=C.φ (Z[j.val]'(hi j)) := congrArg Fin.val h
    have h1 : (Z[i.val]'(hi i))∈degreeGateEdgeVertices (degreeGatePositiveSupport L.toFinset) :=
      hZ ▸ List.mem_toFinset.mpr (List.getElem_mem (hi i))
    have h2 : (Z[j.val]'(hi j))∈degreeGateEdgeVertices (degreeGatePositiveSupport L.toFinset) :=
      hZ ▸ List.mem_toFinset.mpr (List.getElem_mem (hi j))
    have hE := hInj h1 h2 he
    apply Fin.ext
    have hf : (⟨i.val,hi i⟩ : Fin Z.length)=⟨j.val,hi j⟩ :=
      (List.nodup_iff_injective_getElem.mp hNodup) hE
    exact congrArg (fun z : Fin Z.length => z.val) hf
  have hL' : List.ofFn (fun i => (f i).val)=Z.map C.φ := by
    apply List.ext_getElem
    · simpa using hZlen.symm
    · intro n h1 h2
      rw [List.getElem_ofFn,List.getElem_map]
  refine ⟨f,hF,hL',?_⟩
  have hI := congrArg List.toFinset hL'
  rw [degree_gate_list_toFinset_map,hZ] at hI
  rw [←hI]
  ext v
  simp only [mem_image,mem_univ,true_and,List.mem_toFinset,List.mem_ofFn]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
