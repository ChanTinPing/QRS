module

public import CriticalQueryActualStencilPatternCount
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Count all geometries with at most h pieces, not just a fixed
matching of the marked roles. The extra factor depends only on the
number of roles and h (at most five each in the overlap square). -/
theorem actual_ordinal_stencil_up_to_pieces
    (A : AbstractOrdinalFIFO) (cap : ℕ) (hCap : ordinalCapInvariant A cap)
    (m h : ℕ) (F : Finset (I→Fin A.known))
    (hP : ∀ t∈F,(univ.image (actualStencilMarkPiece A hCap.1 m t)).card≤h) :
    F.card ≤ (h^Fintype.card I*Fintype.card I^h)*
      (A.known^h*((cap+2)^(4*Fintype.card I*(m+1)))^Fintype.card I) := by
  classical
  let Z := (I→Fin h)×(Fin h→I)
  let pattern (q : Z) := F.filter (fun t=>
    (∀ i,q.1 (q.2 (q.1 i))=q.1 i) ∧
      ∀ i j,q.1 i=q.1 j→actualStencilMarkPiece A hCap.1 m t i=
        actualStencilMarkPiece A hCap.1 m t j)
  have hCover : F⊆univ.biUnion pattern := by
    intro t ht
    let c := actualStencilMarkPiece A hCap.1 m t
    let C := univ.image c
    let e := C.orderIsoOfFin (rfl : C.card=C.card)
    let col : I→Fin h := fun i=>Fin.castLE (hP t ht) (e.symm ⟨c i,mem_image_of_mem _ (mem_univ i)⟩)
    let rep : Fin h→I := fun k=>if hk : ∃ i,col i=k then Classical.choose hk else Classical.arbitrary I
    have hRep : ∀ i,col (rep (col i))=col i := by
      intro i
      unfold rep
      rw [dite_eq_left (show ∃ j,col j=col i from ⟨i,rfl⟩)]
      exact Classical.choose_spec (show ∃ j,col j=col i from ⟨i,rfl⟩)
    have hEq : ∀ i j,col i=col j→c i=c j := by
      intro i j hij
      have hC : (e.symm ⟨c i,mem_image_of_mem _ (mem_univ i)⟩ : Fin C.card)=
          e.symm ⟨c j,mem_image_of_mem _ (mem_univ j)⟩ := Fin.ext (show (col i).val=(col j).val from congrArg Fin.val hij)
      exact congrArg Subtype.val (e.symm.injective hC)
    exact mem_biUnion.mpr ⟨(col,rep),mem_univ _,mem_filter.mpr ⟨ht,hRep,hEq⟩⟩
  have hCell (q : Z) : (pattern q).card ≤ A.known^h*((cap+2)^(4*Fintype.card I*(m+1)))^Fintype.card I := by
    by_cases hRep : ∀ i,q.1 (q.2 (q.1 i))=q.1 i
    · have H := actual_ordinal_stencil_fixed_pattern_count A cap hCap m (pattern q) q.1 q.2 hRep
        (fun t ht=>((mem_filter.mp ht).2).2)
      simpa using H
    · simp [pattern,hRep]
  have hC := card_biUnion_le_card_mul (univ : Finset Z) pattern _ (fun q _=>hCell q)
  exact (card_le_card hCover).trans (by simpa [Z,Fintype.card_fun,Fintype.card_prod] using hC)

#print axioms actual_ordinal_stencil_up_to_pieces
end
end JSP960.CriticalQuery.FixedSample
